"""Comprehensive test suite for LEAN CAT's zero-dependency MCP JSON-RPC 2.0 stdio server (`leancat mcp`):
- Live subprocess + in-process MCPServer lifecycle tests over BOTH stdio framings:
  - Newline-delimited JSON-RPC (NDJSON)
  - LSP Content-Length: N\\r\\n\\r\\n framing (verifying 100% pure JSON-RPC stdout)
- Protocol methods: initialize, notifications/initialized (zero spurious response), ping,
  tools/list (all 8 read-only tools & JSON schemas), resources/list (12 exploit playbooks),
  resources/read (leancat://exploits/EXP-WORMHOLE), prompts/list & prompts/get
- Live tool execution for all 8 read-only MCP tools:
  - leancat_audit (vulnerable + clean multi-file targets, severity & max_findings filters)
  - leancat_graph (leancat.workspace-graph.v1)
  - leancat_poc (litesvm harness, zero disk writes to target repo)
  - leancat_contracts (leancat.contracts.v1)
  - leancat_verify (LIVE Lean 4 check: VERIFIED_NO_SORRY, 0 sorryAx, .verdict.axioms receipt)
  - leancat_aeneas (LIVE verify_impl=True: aeneas_extracted_rust_implementation, 6/6 proved, 0 sorryAx)
  - leancat_exploits (query="wormhole" and full 12-playbook catalog)
  - leancat_doctor (dummy secrets in env + temp config file never leaked)
- Adversarial security & robustness tests:
  - --root workspace jail blocks ../ traversal & symlink escapes on leancat_audit and leancat_aeneas
  - Remote GitHub URLs blocked by default when --allow-remote is unset
  - Malformed JSON (-32700) recovery, unknown method (-32601), unknown tool (isError: True)
  - Oversized Content-Length and oversized NDJSON payloads rejected cleanly without OOM
- CLI `leancat mcp --print-config` for all 5 clients (claude, cursor, codex, antigravity, generic)
  with and without --root, plus invalid --root error handling (exit 2, empty stdout)
"""
from __future__ import annotations

import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "src"))

from leancat import __version__  # noqa: E402
from leancat.mcp import (  # noqa: E402
    JSONRPC_INVALID_PARAMS,
    JSONRPC_INVALID_REQUEST,
    JSONRPC_METHOD_NOT_FOUND,
    JSONRPC_PARSE_ERROR,
    MAX_MCP_MESSAGE_BYTES,
    MCP_PROTOCOL_VERSIONS,
    SUPPORTED_MCP_CLIENTS,
    MCPFramingError,
    MCPServer,
    read_mcp_message,
    render_mcp_client_config,
    serve_mcp_stdio,
    write_mcp_message,
)

CLI_SCRIPT = ROOT / "leancat_cli.py"
SOLANA_EVALS = ROOT / "evals/solana"
VAULT_ALIASING_VULN = SOLANA_EVALS / "vault-aliasing-vuln"
MULTIFILE_AUTH_SAFE = SOLANA_EVALS / "multifile/cross-file-helper-auth-safe"
MULTIFILE_WRITE_ASYM_VULN = SOLANA_EVALS / "multifile/cross-file-write-asymmetry-vuln"
VAULT_CONTRACT_VALID = SOLANA_EVALS / "contracts/vault-contract-valid"
AENEAS_IMPL_VERIFIED = SOLANA_EVALS / "aeneas-impl-verified"
AENEAS_EXTRACTED_LEAN = AENEAS_IMPL_VERIFIED / "extracted_lean"

EXPECTED_TOOL_NAMES = (
    "leancat_audit",
    "leancat_graph",
    "leancat_poc",
    "leancat_contracts",
    "leancat_verify",
    "leancat_aeneas",
    "leancat_exploits",
    "leancat_doctor",
)


def _encode_ndjson(payload: Dict[str, Any]) -> bytes:
    return (json.dumps(payload, separators=(",", ":")) + "\n").encode("utf-8")


def _encode_content_length(payload: Dict[str, Any]) -> bytes:
    body = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    return f"Content-Length: {len(body)}\r\n\r\n".encode("ascii") + body


def _parse_ndjson_stream(raw: bytes) -> List[Dict[str, Any]]:
    """Strictly parse NDJSON stdout, failing if any non-JSON stray output is present."""
    messages: List[Dict[str, Any]] = []
    for line in raw.splitlines():
        if not line:
            raise AssertionError("Unexpected empty line in NDJSON MCP stdout")
        decoded = json.loads(line.decode("utf-8"))
        if not isinstance(decoded, dict):
            raise AssertionError(f"Expected JSON object frame, got {type(decoded).__name__}")
        messages.append(decoded)
    return messages


def _parse_content_length_stream(raw: bytes) -> List[Dict[str, Any]]:
    """Strictly parse LSP Content-Length frames, verifying zero stray bytes on stdout."""
    messages: List[Dict[str, Any]] = []
    pos = 0
    total = len(raw)
    while pos < total:
        header_end = raw.find(b"\r\n\r\n", pos)
        if header_end == -1:
            raise AssertionError(
                f"Expected Content-Length header terminator at offset {pos}, got {raw[pos:pos + 80]!r}"
            )
        header_block = raw[pos:header_end].decode("ascii")
        headers: Dict[str, str] = {}
        for hline in header_block.split("\r\n"):
            if ":" not in hline:
                raise AssertionError(f"Malformed header line in MCP stdout: {hline!r}")
            k, v = hline.split(":", 1)
            headers[k.strip().lower()] = v.strip()
        if "content-length" not in headers:
            raise AssertionError(f"Missing Content-Length header in block: {header_block!r}")
        length = int(headers["content-length"])
        body_start = header_end + 4
        body_end = body_start + length
        if body_end > total:
            raise AssertionError(
                f"Truncated Content-Length body: expected {length} bytes, only {total - body_start} available"
            )
        body = raw[body_start:body_end]
        decoded = json.loads(body.decode("utf-8"))
        if not isinstance(decoded, dict):
            raise AssertionError(f"Expected JSON object frame, got {type(decoded).__name__}")
        messages.append(decoded)
        pos = body_end
    return messages


def _snapshot_tree(directory: Path) -> Dict[str, str]:
    """Return relative-path -> sha256 snapshot of all files in `directory`."""
    snap: Dict[str, str] = {}
    for p in sorted(directory.rglob("*")):
        rel = str(p.relative_to(directory))
        if p.is_symlink():
            snap[rel] = f"symlink:{os.readlink(p)}"
        elif p.is_file():
            snap[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
        elif p.is_dir():
            snap[rel] = "dir"
    return snap


def _run_mcp_subprocess(
    stdin_bytes: bytes,
    *,
    extra_args: Tuple[str, ...] = (),
    env_overrides: Optional[Dict[str, Optional[str]]] = None,
    timeout: int = 120,
) -> subprocess.CompletedProcess:
    env = dict(os.environ)
    if env_overrides:
        for k, v in env_overrides.items():
            if v is None:
                env.pop(k, None)
            else:
                env[k] = v
    cmd = [sys.executable, str(CLI_SCRIPT), "mcp", *extra_args]
    return subprocess.run(
        cmd,
        input=stdin_bytes,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        cwd=str(ROOT),
        env=env,
        timeout=timeout,
    )


def _call_tool_inprocess(
    server: MCPServer,
    tool_name: str,
    arguments: Optional[Dict[str, Any]] = None,
    msg_id: int = 1,
) -> Dict[str, Any]:
    resp = server.handle_message(
        {
            "jsonrpc": "2.0",
            "id": msg_id,
            "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments or {}},
        }
    )
    assert resp is not None
    return resp


class TestMCPTransportFraming(unittest.TestCase):
    """Test low-level dual framing helpers and in-process stdio loop."""

    def test_read_write_ndjson_and_content_length_roundtrip(self) -> None:
        msg = {"jsonrpc": "2.0", "id": 1, "method": "ping", "params": {}}

        buf_nd = io.BytesIO()
        write_mcp_message(buf_nd, msg, framing="ndjson")
        self.assertTrue(buf_nd.getvalue().endswith(b"\n"))
        self.assertNotIn(b"Content-Length:", buf_nd.getvalue())
        buf_nd.seek(0)
        decoded, framing = read_mcp_message(buf_nd)
        self.assertEqual(decoded, msg)
        self.assertEqual(framing, "ndjson")
        self.assertEqual(read_mcp_message(buf_nd), (None, None))

        buf_cl = io.BytesIO()
        write_mcp_message(buf_cl, msg, framing="content-length")
        raw_cl = buf_cl.getvalue()
        self.assertTrue(raw_cl.startswith(b"Content-Length: "))
        self.assertIn(b"\r\n\r\n", raw_cl)
        buf_cl.seek(0)
        decoded_cl, framing_cl = read_mcp_message(buf_cl)
        self.assertEqual(decoded_cl, msg)
        self.assertEqual(framing_cl, "content-length")
        self.assertEqual(read_mcp_message(buf_cl), (None, None))

    def test_inprocess_serve_mcp_stdio_ndjson_and_content_length(self) -> None:
        requests = [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {"protocolVersion": MCP_PROTOCOL_VERSIONS[0]},
            },
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 2, "method": "ping"},
        ]

        # NDJSON in-process
        in_nd = io.BytesIO(b"".join(_encode_ndjson(r) for r in requests))
        out_nd = io.BytesIO()
        rc_nd = serve_mcp_stdio(root=ROOT, stdin=in_nd, stdout=out_nd)
        self.assertEqual(rc_nd, 0)
        nd_msgs = _parse_ndjson_stream(out_nd.getvalue())
        self.assertEqual([m["id"] for m in nd_msgs], [1, 2])
        self.assertEqual(nd_msgs[0]["result"]["serverInfo"]["name"], "leancat")
        self.assertEqual(nd_msgs[1]["result"], {})

        # Content-Length in-process
        in_cl = io.BytesIO(b"".join(_encode_content_length(r) for r in requests))
        out_cl = io.BytesIO()
        rc_cl = serve_mcp_stdio(root=ROOT, stdin=in_cl, stdout=out_cl)
        self.assertEqual(rc_cl, 0)
        cl_msgs = _parse_content_length_stream(out_cl.getvalue())
        self.assertEqual([m["id"] for m in cl_msgs], [1, 2])
        self.assertEqual(cl_msgs[0]["result"]["protocolVersion"], MCP_PROTOCOL_VERSIONS[0])
        self.assertEqual(cl_msgs[1]["result"], {})


class TestMCPLiveSubprocessLifecycle(unittest.TestCase):
    """Test BOTH stdio framings against a real live `leancat mcp` subprocess."""

    def _assert_lifecycle_responses(self, responses: List[Dict[str, Any]]) -> None:
        # Expect exactly 7 responses (notifications/initialized MUST produce zero response)
        self.assertEqual([r["id"] for r in responses], [1, 2, 3, 4, 5, 6, 7])
        for r in responses:
            self.assertEqual(r.get("jsonrpc"), "2.0")
            self.assertNotIn("error", r)

        # 1: initialize
        init_res = responses[0]["result"]
        self.assertEqual(init_res["protocolVersion"], MCP_PROTOCOL_VERSIONS[0])
        self.assertEqual(init_res["serverInfo"]["name"], "leancat")
        self.assertEqual(init_res["serverInfo"]["version"], __version__)
        caps = init_res["capabilities"]
        self.assertIn("tools", caps)
        self.assertIn("resources", caps)
        self.assertIn("prompts", caps)

        # 2: ping
        self.assertEqual(responses[1]["result"], {})

        # 3: tools/list
        tools = responses[2]["result"]["tools"]
        tool_names = tuple(t["name"] for t in tools)
        self.assertEqual(len(tools), 8)
        self.assertEqual(tool_names, EXPECTED_TOOL_NAMES)
        for tool in tools:
            self.assertTrue(tool["description"].strip())
            schema = tool["inputSchema"]
            self.assertEqual(schema["type"], "object")
            self.assertIsInstance(schema["properties"], dict)
            self.assertIsInstance(schema["required"], list)
            self.assertFalse(schema.get("additionalProperties", True))
            annotations = tool["annotations"]
            self.assertIs(annotations["readOnlyHint"], True)
            self.assertIs(annotations["destructiveHint"], False)
            self.assertIs(annotations["idempotentHint"], True)
            self.assertIs(annotations["openWorldHint"], False)

        # 4: resources/list
        resources = responses[3]["result"]["resources"]
        self.assertEqual(len(resources), 12)
        uris = {res["uri"] for res in resources}
        self.assertIn("leancat://exploits/EXP-WORMHOLE", uris)
        for res in resources:
            self.assertTrue(res["uri"].startswith("leancat://exploits/"))
            self.assertEqual(res["mimeType"], "application/json")

        # 5: resources/read (EXP-WORMHOLE)
        contents = responses[4]["result"]["contents"]
        self.assertEqual(len(contents), 1)
        self.assertEqual(contents[0]["uri"], "leancat://exploits/EXP-WORMHOLE")
        self.assertEqual(contents[0]["mimeType"], "application/json")
        wormhole = json.loads(contents[0]["text"])
        self.assertEqual(wormhole["id"], "EXP-WORMHOLE")
        self.assertIn("Wormhole", wormhole["incident"])
        self.assertTrue(wormhole["audit_checklist"])

        # 6: prompts/list
        prompts = responses[5]["result"]["prompts"]
        prompt_names = {p["name"] for p in prompts}
        self.assertEqual(
            prompt_names, {"solana-audit-workflow", "solana-pr-security-review"}
        )

        # 7: prompts/get (solana-audit-workflow)
        prompt_res = responses[6]["result"]
        self.assertTrue(prompt_res["description"])
        msgs = prompt_res["messages"]
        self.assertEqual(len(msgs), 1)
        self.assertEqual(msgs[0]["role"], "user")
        prompt_text = msgs[0]["content"]["text"]
        self.assertIn("evals/solana/vault-aliasing-vuln", prompt_text)
        self.assertIn("leancat_audit", prompt_text)
        self.assertIn("leancat_verify", prompt_text)

    def _lifecycle_requests(self) -> List[Dict[str, Any]]:
        return [
            {
                "jsonrpc": "2.0",
                "id": 1,
                "method": "initialize",
                "params": {
                    "protocolVersion": MCP_PROTOCOL_VERSIONS[0],
                    "clientInfo": {"name": "test-client", "version": "1.0.0"},
                },
            },
            # Notification: NO id -> MUST emit ZERO response
            {"jsonrpc": "2.0", "method": "notifications/initialized"},
            {"jsonrpc": "2.0", "id": 2, "method": "ping"},
            {"jsonrpc": "2.0", "id": 3, "method": "tools/list"},
            {"jsonrpc": "2.0", "id": 4, "method": "resources/list"},
            {
                "jsonrpc": "2.0",
                "id": 5,
                "method": "resources/read",
                "params": {"uri": "leancat://exploits/EXP-WORMHOLE"},
            },
            {"jsonrpc": "2.0", "id": 6, "method": "prompts/list"},
            {
                "jsonrpc": "2.0",
                "id": 7,
                "method": "prompts/get",
                "params": {
                    "name": "solana-audit-workflow",
                    "arguments": {"path": "evals/solana/vault-aliasing-vuln"},
                },
            },
        ]

    def test_live_subprocess_ndjson_lifecycle(self) -> None:
        stdin_bytes = b"".join(_encode_ndjson(req) for req in self._lifecycle_requests())
        proc = _run_mcp_subprocess(stdin_bytes, extra_args=("--root", str(ROOT)))
        self.assertEqual(proc.returncode, 0, msg=f"stderr: {proc.stderr.decode('utf-8', 'replace')}")
        # Verify pure NDJSON stdout with zero stray banner/log lines
        self.assertNotIn(b"Content-Length:", proc.stdout)
        responses = _parse_ndjson_stream(proc.stdout)
        self._assert_lifecycle_responses(responses)

    def test_live_subprocess_content_length_lifecycle(self) -> None:
        stdin_bytes = b"".join(
            _encode_content_length(req) for req in self._lifecycle_requests()
        )
        proc = _run_mcp_subprocess(stdin_bytes, extra_args=("--root", str(ROOT)))
        self.assertEqual(proc.returncode, 0, msg=f"stderr: {proc.stderr.decode('utf-8', 'replace')}")
        # Verify responses strictly match Content-Length framing and stdout is 100% pure JSON-RPC
        self.assertTrue(proc.stdout.startswith(b"Content-Length: "))
        responses = _parse_content_length_stream(proc.stdout)
        self._assert_lifecycle_responses(responses)

    def test_initialize_version_negotiation_and_pr_prompt_inprocess(self) -> None:
        server = MCPServer(root=ROOT)

        # Older supported protocol version is echoed back
        resp_old = server.handle_message(
            {
                "jsonrpc": "2.0",
                "id": "v1",
                "method": "initialize",
                "params": {"protocolVersion": "2024-11-05"},
            }
        )
        assert resp_old is not None
        self.assertEqual(resp_old["result"]["protocolVersion"], "2024-11-05")

        # Unknown future protocol version falls back to latest supported version
        resp_unknown = server.handle_message(
            {
                "jsonrpc": "2.0",
                "id": "v2",
                "method": "initialize",
                "params": {"protocolVersion": "2099-01-01"},
            }
        )
        assert resp_unknown is not None
        self.assertEqual(resp_unknown["result"]["protocolVersion"], MCP_PROTOCOL_VERSIONS[0])

        # Notification without id returns None
        self.assertIsNone(
            server.handle_message({"jsonrpc": "2.0", "method": "notifications/initialized"})
        )
        self.assertIsNone(
            server.handle_message(
                {"jsonrpc": "2.0", "method": "notifications/cancelled", "params": {"requestId": 9}}
            )
        )

        # Second prompt: solana-pr-security-review
        pr_prompt = server.handle_message(
            {
                "jsonrpc": "2.0",
                "id": "p2",
                "method": "prompts/get",
                "params": {"name": "solana-pr-security-review", "arguments": {"path": "programs/vault"}},
            }
        )
        assert pr_prompt is not None
        text = pr_prompt["result"]["messages"][0]["content"]["text"]
        self.assertIn("programs/vault", text)
        self.assertIn("leancat_contracts", text)
        self.assertIn("leancat_exploits", text)


class TestMCPAllEightToolsLive(unittest.TestCase):
    """Live tool call tests covering all 8 LEAN CAT MCP tools."""

    def setUp(self) -> None:
        self.server = MCPServer(root=ROOT)

    def _assert_tool_ok(self, resp: Dict[str, Any]) -> Dict[str, Any]:
        self.assertEqual(resp.get("jsonrpc"), "2.0")
        self.assertNotIn("error", resp)
        result = resp["result"]
        self.assertIs(result["isError"], False)
        self.assertEqual(len(result["content"]), 1)
        self.assertEqual(result["content"][0]["type"], "text")
        parsed_text = json.loads(result["content"][0]["text"])
        self.assertEqual(parsed_text, result["structuredContent"])
        return result["structuredContent"]

    def test_tool_1_leancat_audit_vuln_and_clean(self) -> None:
        # Vulnerable target: vault-aliasing-vuln should find SOL-004 and SOL-008
        vuln_resp = _call_tool_inprocess(
            self.server,
            "leancat_audit",
            {"path": str(VAULT_ALIASING_VULN)},
            msg_id=10,
        )
        vuln = self._assert_tool_ok(vuln_resp)
        self.assertEqual(vuln["format"], "leancat.mcp.audit.v1")
        rule_ids = {f["rule_id"] for f in vuln["findings"]}
        self.assertIn("SOL-004", rule_ids)
        self.assertIn("SOL-008", rule_ids)
        self.assertGreater(vuln["risk_score"], 0)
        self.assertIn("readiness", vuln)
        self.assertIn("workspace_graph", vuln)
        self.assertIn("formal_verification", vuln)

        # Severity & max_findings filter test
        capped_resp = _call_tool_inprocess(
            self.server,
            "leancat_audit",
            {"path": str(VAULT_ALIASING_VULN), "severity": "high", "max_findings": 1},
            msg_id=11,
        )
        capped = self._assert_tool_ok(capped_resp)
        self.assertEqual(capped["severity_filter"], "high")
        self.assertEqual(len(capped["findings"]), 1)
        self.assertEqual(capped["findings_returned"], 1)
        self.assertTrue(capped["findings_truncated"])

        # Clean multi-file target: cross-file-helper-auth-safe -> 0 findings
        safe_resp = _call_tool_inprocess(
            self.server,
            "leancat_audit",
            {"path": str(MULTIFILE_AUTH_SAFE)},
            msg_id=12,
        )
        safe = self._assert_tool_ok(safe_resp)
        self.assertEqual(safe["findings"], [])
        self.assertEqual(safe["findings_returned"], 0)
        self.assertFalse(safe["findings_truncated"])

    def test_tool_2_leancat_graph(self) -> None:
        resp = _call_tool_inprocess(
            self.server,
            "leancat_graph",
            {"path": str(MULTIFILE_WRITE_ASYM_VULN)},
            msg_id=20,
        )
        graph = self._assert_tool_ok(resp)
        self.assertEqual(graph["format"], "leancat.workspace-graph.v1")
        self.assertTrue(graph["multi_file"])
        self.assertGreaterEqual(graph["files_indexed"], 2)
        self.assertTrue(graph.get("modules"))

    def test_tool_3_leancat_poc_readonly_no_disk_writes(self) -> None:
        # Copy target into an isolated temp workspace to guarantee zero disk writes
        with tempfile.TemporaryDirectory() as tmp:
            jail = Path(tmp).resolve()
            target_copy = jail / "vault-aliasing-vuln"
            shutil.copytree(VAULT_ALIASING_VULN, target_copy)
            before = _snapshot_tree(jail)

            srv = MCPServer(root=jail)
            resp = _call_tool_inprocess(
                srv,
                "leancat_poc",
                {"path": "vault-aliasing-vuln", "harness": "litesvm"},
                msg_id=30,
            )
            poc_suite = self._assert_tool_ok(resp)
            self.assertEqual(poc_suite["format"], "leancat.poc.v1")
            self.assertEqual(poc_suite["harness"], "litesvm")
            pocs = poc_suite.get("pocs") or []
            self.assertGreater(len(pocs), 0)
            self.assertTrue(any("LiteSVM" in str(p.get("rust_code", "")) for p in pocs))

            after = _snapshot_tree(jail)
            self.assertEqual(before, after, "leancat_poc MUST NOT write any files to target repo")

    def test_tool_4_leancat_contracts(self) -> None:
        resp = _call_tool_inprocess(
            self.server,
            "leancat_contracts",
            {"path": str(VAULT_CONTRACT_VALID)},
            msg_id=40,
        )
        data = self._assert_tool_ok(resp)
        self.assertEqual(data["format"], "leancat.contracts.v1")
        self.assertGreaterEqual(data["count"], 1)
        self.assertEqual(len(data["contracts"]), data["count"])
        for contract in data["contracts"]:
            self.assertTrue(contract.get("lean_signature"))
            self.assertIsInstance(contract.get("lean_spec"), dict)

    def test_tool_5_leancat_verify_live_lean4_and_axioms_receipt(self) -> None:
        # Copy target to temp dir to also confirm zero files are written to target repo
        with tempfile.TemporaryDirectory() as tmp:
            jail = Path(tmp).resolve()
            target_copy = jail / "vault-contract-valid"
            shutil.copytree(VAULT_CONTRACT_VALID, target_copy)
            before = _snapshot_tree(jail)

            # Run over a REAL live subprocess with NDJSON framing to prove pure stdout during Lean 4 execution
            reqs = [
                {
                    "jsonrpc": "2.0",
                    "id": 50,
                    "method": "tools/call",
                    "params": {
                        "name": "leancat_verify",
                        "arguments": {"path": "vault-contract-valid"},
                    },
                }
            ]
            proc = _run_mcp_subprocess(
                b"".join(_encode_ndjson(r) for r in reqs),
                extra_args=("--root", str(jail)),
            )
            self.assertEqual(
                proc.returncode,
                0,
                msg=f"stderr: {proc.stderr.decode('utf-8', 'replace')}",
            )
            responses = _parse_ndjson_stream(proc.stdout)
            self.assertEqual(len(responses), 1)
            payload = self._assert_tool_ok(responses[0])

            self.assertEqual(payload["verdict"], "VERIFIED_NO_SORRY")
            self.assertIsNone(payload.get("verdict_axioms_path"))
            results = payload["results"]
            self.assertGreater(len(results), 0)
            for item in results:
                self.assertEqual(item["status"], "proved")
                self.assertNotIn("sorryAx", item.get("axioms", []))

            receipt = payload["verdict_axioms_text"]
            self.assertIsInstance(receipt, str)
            self.assertIn("FORMAT: leancat.verdict.axioms.v1", receipt)
            self.assertIn("VERDICT: VERIFIED_NO_SORRY", receipt)
            self.assertNotIn("sorryAx", receipt)

            after = _snapshot_tree(jail)
            self.assertEqual(before, after, "leancat_verify MUST NOT write files into target repo")

    def test_tool_6_leancat_aeneas_live_verify_impl(self) -> None:
        before = _snapshot_tree(AENEAS_IMPL_VERIFIED)
        resp = _call_tool_inprocess(
            self.server,
            "leancat_aeneas",
            {
                "path": str(AENEAS_IMPL_VERIFIED),
                "extracted_lean_dir": str(AENEAS_EXTRACTED_LEAN),
                "verify_impl": True,
            },
            msg_id=60,
        )
        payload = self._assert_tool_ok(resp)
        self.assertEqual(payload["format"], "leancat.aeneas.v1")
        self.assertIn("toolchain", payload)
        self.assertIn("readiness", payload)

        impl = payload["implementation_verification"]
        self.assertIsInstance(impl, dict)
        self.assertEqual(impl["implementation_link"], "aeneas_extracted_rust_implementation")
        self.assertEqual(impl["verdict"], "VERIFIED_NO_SORRY")
        self.assertEqual(impl["status"], "proved")
        results = impl["results"]
        self.assertEqual(len(results), 6)
        self.assertEqual(sum(1 for r in results if r.get("status") == "proved"), 6)
        for item in results:
            self.assertNotIn("sorryAx", item.get("axioms", []))
        self.assertIn("VERIFIED_NO_SORRY", impl["verdict_axioms_text"])
        self.assertNotIn("sorryAx", impl["verdict_axioms_text"])

        after = _snapshot_tree(AENEAS_IMPL_VERIFIED)
        self.assertEqual(before, after, "leancat_aeneas MUST NOT write files into target repo")

    def test_tool_7_leancat_exploits(self) -> None:
        resp_q = _call_tool_inprocess(
            self.server, "leancat_exploits", {"query": "wormhole"}, msg_id=70
        )
        filtered = self._assert_tool_ok(resp_q)
        self.assertEqual(filtered["format"], "leancat.exploits.v1")
        self.assertEqual(filtered["query"], "wormhole")
        self.assertGreaterEqual(filtered["count"], 1)
        ids = {e["id"] for e in filtered["exploits"]}
        self.assertIn("EXP-WORMHOLE", ids)

        resp_all = _call_tool_inprocess(self.server, "leancat_exploits", {}, msg_id=71)
        catalog = self._assert_tool_ok(resp_all)
        self.assertEqual(catalog["count"], 12)
        self.assertEqual(len(catalog["exploits"]), 12)

    def test_tool_8_leancat_doctor_masks_secrets_env_and_config(self) -> None:
        dummy_env_openai = "sk-test-SUPERSECRET-OPENAI-9876543210-DO-NOT-LEAK"
        dummy_env_anthropic = "sk-ant-SUPERSECRET-ANTHROPIC-1122334455-DO-NOT-LEAK"
        dummy_cfg_gemini = "AIzaSy-SUPERSECRET-GEMINI-CFG-6677889900-DO-NOT-LEAK"

        with tempfile.TemporaryDirectory() as tmp:
            cfg_path = Path(tmp).resolve() / "leancat_test_config.json"
            cfg_data = {
                "version": 1,
                "default_provider": "gemini",
                "keys": {"gemini": dummy_cfg_gemini},
                "models": {"gemini": "gemini-2.5-pro"},
            }
            cfg_path.write_text(json.dumps(cfg_data), encoding="utf-8")
            os.chmod(cfg_path, 0o600)

            reqs = [
                {
                    "jsonrpc": "2.0",
                    "id": 80,
                    "method": "tools/call",
                    "params": {"name": "leancat_doctor", "arguments": {}},
                }
            ]
            proc = _run_mcp_subprocess(
                b"".join(_encode_content_length(r) for r in reqs),
                env_overrides={
                    "LEANCAT_CONFIG": str(cfg_path),
                    "OPENAI_API_KEY": dummy_env_openai,
                    "ANTHROPIC_API_KEY": dummy_env_anthropic,
                    "GEMINI_API_KEY": None,
                    "GOOGLE_API_KEY": None,
                },
            )
            self.assertEqual(
                proc.returncode,
                0,
                msg=f"stderr: {proc.stderr.decode('utf-8', 'replace')}",
            )
            raw_stdout = proc.stdout.decode("utf-8", "replace")
            raw_stderr = proc.stderr.decode("utf-8", "replace")
            for secret in (dummy_env_openai, dummy_env_anthropic, dummy_cfg_gemini):
                self.assertNotIn(secret, raw_stdout)
                self.assertNotIn(secret, raw_stderr)

            responses = _parse_content_length_stream(proc.stdout)
            self.assertEqual(len(responses), 1)
            doc = self._assert_tool_ok(responses[0])
            self.assertEqual(doc["format"], "leancat.doctor.v1")
            self.assertEqual(doc["version"], __version__)
            self.assertIn("python_version", doc)
            self.assertIn("lean", doc)
            serialized = json.dumps(doc)
            for secret in (dummy_env_openai, dummy_env_anthropic, dummy_cfg_gemini):
                self.assertNotIn(secret, serialized)
            # Confirm providers show up as configured with masked keys, not plaintext
            providers = doc.get("providers") or {}
            self.assertTrue(providers.get("gemini", {}).get("configured"))
            self.assertTrue(providers.get("openai", {}).get("configured"))
            self.assertTrue(providers.get("anthropic", {}).get("configured"))


class TestMCPAdversarialSecurityAndRobustness(unittest.TestCase):
    """Adversarial security, jail escape, malformed JSON, and oversized frame tests."""

    def test_root_jail_blocks_traversal_and_symlinks_on_audit_and_aeneas(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            jail = base / "jail"
            outside = base / "outside"
            jail.mkdir()
            outside.mkdir()

            # Valid Rust program inside jail
            in_prog = jail / "in_prog"
            shutil.copytree(AENEAS_IMPL_VERIFIED, in_prog)

            # Outside Rust program + outside Lean dir
            out_prog = outside / "secret_prog"
            shutil.copytree(VAULT_ALIASING_VULN, out_prog)
            out_lean = outside / "secret_lean"
            shutil.copytree(AENEAS_EXTRACTED_LEAN, out_lean)

            # Symlinks inside jail escaping to outside
            sym_escape_prog = jail / "escape_prog_link"
            sym_escape_prog.symlink_to(out_prog)

            sym_escape_lean = jail / "escape_lean_link"
            sym_escape_lean.symlink_to(out_lean)

            server = MCPServer(root=jail)

            # 1. ../ path traversal on leancat_audit
            r1 = _call_tool_inprocess(
                server, "leancat_audit", {"path": "../outside/secret_prog"}, msg_id=1
            )
            self.assertIs(r1["result"]["isError"], True)
            self.assertIn("escapes configured workspace root", r1["result"]["content"][0]["text"])

            # 2. Absolute path outside jail on leancat_audit
            r2 = _call_tool_inprocess(
                server, "leancat_audit", {"path": str(out_prog)}, msg_id=2
            )
            self.assertIs(r2["result"]["isError"], True)
            self.assertIn("escapes configured workspace root", r2["result"]["content"][0]["text"])

            # 3. Symlink inside jail pointing outside on leancat_audit
            r3 = _call_tool_inprocess(
                server, "leancat_audit", {"path": "escape_prog_link"}, msg_id=3
            )
            self.assertIs(r3["result"]["isError"], True)
            self.assertIn("escapes configured workspace root", r3["result"]["content"][0]["text"])

            # 4. ../ traversal on leancat_aeneas extracted_lean_dir
            r4 = _call_tool_inprocess(
                server,
                "leancat_aeneas",
                {
                    "path": "in_prog",
                    "extracted_lean_dir": "../outside/secret_lean",
                    "verify_impl": True,
                },
                msg_id=4,
            )
            self.assertIs(r4["result"]["isError"], True)
            self.assertIn("escapes configured workspace root", r4["result"]["content"][0]["text"])

            # 5. Symlink escape on leancat_aeneas extracted_lean_dir
            r5 = _call_tool_inprocess(
                server,
                "leancat_aeneas",
                {
                    "path": "in_prog",
                    "extracted_lean_dir": "escape_lean_link",
                    "verify_impl": True,
                },
                msg_id=5,
            )
            self.assertIs(r5["result"]["isError"], True)
            self.assertIn("escapes configured workspace root", r5["result"]["content"][0]["text"])

            # 6. NUL byte / control char injection in path
            r6 = _call_tool_inprocess(
                server, "leancat_audit", {"path": "in_prog\x00/etc/passwd"}, msg_id=6
            )
            self.assertIs(r6["result"]["isError"], True)
            self.assertIn("control characters", r6["result"]["content"][0]["text"])

    def test_remote_github_url_blocked_by_default(self) -> None:
        server = MCPServer(root=ROOT, allow_remote=False)

        for bad_url in (
            "https://github.com/org/repo",
            "git@github.com:org/repo.git",
            "file:///etc/passwd",
        ):
            resp = _call_tool_inprocess(
                server, "leancat_audit", {"path": bad_url}, msg_id=101
            )
            self.assertIs(resp["result"]["isError"], True)
            err_text = resp["result"]["content"][0]["text"].lower()
            self.assertIn("disabled", err_text)

        # Also verify over real subprocess without --allow-remote
        req = {
            "jsonrpc": "2.0",
            "id": 102,
            "method": "tools/call",
            "params": {
                "name": "leancat_audit",
                "arguments": {"path": "https://github.com/org/repo"},
            },
        }
        proc = _run_mcp_subprocess(_encode_ndjson(req))
        self.assertEqual(proc.returncode, 0)
        resps = _parse_ndjson_stream(proc.stdout)
        self.assertEqual(len(resps), 1)
        self.assertIs(resps[0]["result"]["isError"], True)
        self.assertIn("--allow-remote", resps[0]["result"]["content"][0]["text"])

    def test_malformed_json_unknown_method_and_unknown_tool_recovery(self) -> None:
        # Send malformed NDJSON, then unknown method, then unknown tool, then valid ping
        # Server MUST return -32700, -32601, isError: True, and stay alive for ping!
        stdin_bytes = (
            b"{not valid json\n"
            + _encode_ndjson({"jsonrpc": "2.0", "id": 2, "method": "no/such/method"})
            + _encode_ndjson(
                {
                    "jsonrpc": "2.0",
                    "id": 3,
                    "method": "tools/call",
                    "params": {"name": "leancat_does_not_exist", "arguments": {}},
                }
            )
            + _encode_ndjson({"jsonrpc": "2.0", "id": 4, "method": "ping"})
        )
        proc = _run_mcp_subprocess(stdin_bytes)
        self.assertEqual(proc.returncode, 0, msg=f"stderr: {proc.stderr.decode('utf-8', 'replace')}")
        resps = _parse_ndjson_stream(proc.stdout)
        self.assertEqual(len(resps), 4)

        # 1: Parse error (-32700)
        self.assertIsNone(resps[0]["id"])
        self.assertEqual(resps[0]["error"]["code"], JSONRPC_PARSE_ERROR)

        # 2: Method not found (-32601)
        self.assertEqual(resps[1]["id"], 2)
        self.assertEqual(resps[1]["error"]["code"], JSONRPC_METHOD_NOT_FOUND)

        # 3: Unknown tool -> MCP isError: True
        self.assertEqual(resps[2]["id"], 3)
        self.assertIs(resps[2]["result"]["isError"], True)
        self.assertIn("Unknown", resps[2]["result"]["content"][0]["text"])

        # 4: Server stayed alive and answered ping cleanly
        self.assertEqual(resps[3]["id"], 4)
        self.assertEqual(resps[3]["result"], {})

    def test_malformed_content_length_json_recovers(self) -> None:
        bad_body = b"{broken"
        bad_frame = f"Content-Length: {len(bad_body)}\r\n\r\n".encode("ascii") + bad_body
        good_frame = _encode_content_length({"jsonrpc": "2.0", "id": 9, "method": "ping"})
        proc = _run_mcp_subprocess(bad_frame + good_frame)
        self.assertEqual(proc.returncode, 0)
        resps = _parse_content_length_stream(proc.stdout)
        self.assertEqual(len(resps), 2)
        self.assertEqual(resps[0]["error"]["code"], JSONRPC_PARSE_ERROR)
        self.assertEqual(resps[1]["id"], 9)
        self.assertEqual(resps[1]["result"], {})

    def test_oversized_content_length_and_ndjson_rejected_without_oom(self) -> None:
        # 1. Huge Content-Length (10 GB) rejected immediately without allocating memory
        huge_header = b"Content-Length: 10000000000\r\n\r\n"
        with self.assertRaises(MCPFramingError) as ctx:
            read_mcp_message(io.BytesIO(huge_header))
        self.assertEqual(ctx.exception.code, JSONRPC_INVALID_REQUEST)
        self.assertEqual(ctx.exception.framing, "content-length")

        # Live subprocess: Content-Length exceeding MAX_MCP_MESSAGE_BYTES returns -32600 cleanly
        oversized_cl = f"Content-Length: {MAX_MCP_MESSAGE_BYTES + 1}\r\n\r\n".encode("ascii")
        proc_cl = _run_mcp_subprocess(oversized_cl)
        self.assertEqual(proc_cl.returncode, 0)
        cl_resps = _parse_content_length_stream(proc_cl.stdout)
        self.assertEqual(len(cl_resps), 1)
        self.assertEqual(cl_resps[0]["error"]["code"], JSONRPC_INVALID_REQUEST)
        self.assertIn("exceeds maximum size", cl_resps[0]["error"]["message"])

        # 2. Oversized NDJSON line exceeding MAX_MCP_MESSAGE_BYTES rejected cleanly and recovers
        oversized_nd = (
            b'{"jsonrpc":"2.0","id":1,"method":"ping","pad":"'
            + (b"x" * (MAX_MCP_MESSAGE_BYTES + 256))
            + b'"}\n'
            + _encode_ndjson({"jsonrpc": "2.0", "id": 2, "method": "ping"})
        )
        proc_nd = _run_mcp_subprocess(oversized_nd)
        self.assertEqual(proc_nd.returncode, 0)
        nd_resps = _parse_ndjson_stream(proc_nd.stdout)
        self.assertEqual(len(nd_resps), 2)
        self.assertEqual(nd_resps[0]["error"]["code"], JSONRPC_INVALID_REQUEST)
        self.assertEqual(nd_resps[1]["id"], 2)
        self.assertEqual(nd_resps[1]["result"], {})

    def test_invalid_params_and_protocol_edge_cases(self) -> None:
        server = MCPServer(root=ROOT)

        # Invalid jsonrpc version
        bad_ver = server.handle_message({"jsonrpc": "1.0", "id": 1, "method": "ping"})
        assert bad_ver is not None
        self.assertEqual(bad_ver["error"]["code"], JSONRPC_INVALID_REQUEST)

        # Unknown resource URI -> -32602
        bad_res = server.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 2,
                "method": "resources/read",
                "params": {"uri": "leancat://exploits/EXP-NOPE"},
            }
        )
        assert bad_res is not None
        self.assertEqual(bad_res["error"]["code"], JSONRPC_INVALID_PARAMS)

        # Unknown prompt -> -32602
        bad_prompt = server.handle_message(
            {
                "jsonrpc": "2.0",
                "id": 3,
                "method": "prompts/get",
                "params": {"name": "no-such-prompt"},
            }
        )
        assert bad_prompt is not None
        self.assertEqual(bad_prompt["error"]["code"], JSONRPC_INVALID_PARAMS)

        # Unknown argument rejected by tool schema validation
        bad_arg = _call_tool_inprocess(
            server,
            "leancat_audit",
            {"path": str(VAULT_ALIASING_VULN), "bogus_flag": True},
            msg_id=4,
        )
        self.assertIs(bad_arg["result"]["isError"], True)
        self.assertIn("Unknown argument", bad_arg["result"]["content"][0]["text"])


class TestMCPCLIPrintConfig(unittest.TestCase):
    """Test `leancat mcp --print-config` for all 5 clients (with & without --root) and CLI error guards."""

    def test_print_config_all_five_clients_without_and_with_root(self) -> None:
        self.assertEqual(
            SUPPORTED_MCP_CLIENTS,
            ("claude", "cursor", "codex", "antigravity", "generic"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            jail_root = Path(tmp).resolve()
            resolved_root_str = str(jail_root)

            for client in SUPPORTED_MCP_CLIENTS:
                # Without --root
                p_plain = subprocess.run(
                    [sys.executable, str(CLI_SCRIPT), "mcp", "--print-config", client],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    cwd=str(ROOT),
                    text=True,
                    timeout=30,
                )
                self.assertEqual(p_plain.returncode, 0, msg=f"{client}: {p_plain.stderr}")
                self.assertEqual(p_plain.stderr, "")
                out_plain = p_plain.stdout

                # With --root
                p_rooted = subprocess.run(
                    [
                        sys.executable,
                        str(CLI_SCRIPT),
                        "mcp",
                        "--print-config",
                        client,
                        "--root",
                        resolved_root_str,
                    ],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    cwd=str(ROOT),
                    text=True,
                    timeout=30,
                )
                self.assertEqual(p_rooted.returncode, 0, msg=f"{client} --root: {p_rooted.stderr}")
                self.assertEqual(p_rooted.stderr, "")
                out_rooted = p_rooted.stdout

                # Matches direct render_mcp_client_config output
                self.assertEqual(out_plain, render_mcp_client_config(client))
                self.assertEqual(out_rooted, render_mcp_client_config(client, root=jail_root))

                if client == "claude":
                    self.assertIn("claude mcp add leancat -- leancat mcp", out_plain)
                    self.assertIn("--root", out_rooted)
                    self.assertIn(resolved_root_str, out_rooted)
                    # Embedded JSON block in claude snippet must be valid JSON
                    json_part = out_rooted.split("# Or add to .mcp.json:\n", 1)[1]
                    parsed = json.loads(json_part)
                    self.assertEqual(
                        parsed["mcpServers"]["leancat"]["args"],
                        ["mcp", "--root", resolved_root_str],
                    )
                elif client == "codex":
                    self.assertIn("[mcp_servers.leancat]", out_plain)
                    self.assertIn('command = "leancat"', out_plain)
                    self.assertIn('args = ["mcp"]', out_plain)
                    self.assertIn("[mcp_servers.leancat]", out_rooted)
                    self.assertIn("--root", out_rooted)
                    self.assertIn(resolved_root_str, out_rooted)
                else:
                    # cursor, antigravity, generic -> pure JSON mcpServers block
                    parsed_plain = json.loads(out_plain)
                    self.assertEqual(
                        parsed_plain["mcpServers"]["leancat"],
                        {"command": "leancat", "args": ["mcp"]},
                    )
                    parsed_rooted = json.loads(out_rooted)
                    self.assertEqual(
                        parsed_rooted["mcpServers"]["leancat"],
                        {
                            "command": "leancat",
                            "args": ["mcp", "--root", resolved_root_str],
                        },
                    )

    def test_cli_invalid_root_exits_2_on_stderr_with_empty_stdout(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            missing = Path(tmp) / "does-not-exist"
            regular_file = Path(tmp) / "not-a-dir.txt"
            regular_file.write_text("hi", encoding="utf-8")

            for bad_root in (missing, regular_file):
                proc = subprocess.run(
                    [sys.executable, str(CLI_SCRIPT), "mcp", "--root", str(bad_root)],
                    input=b"",
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    cwd=str(ROOT),
                    timeout=30,
                )
                self.assertEqual(proc.returncode, 2)
                self.assertEqual(proc.stdout, b"", "stdout MUST stay empty on CLI error")
                self.assertIn(
                    b"does not exist or is not a directory", proc.stderr
                )


if __name__ == "__main__":
    unittest.main()

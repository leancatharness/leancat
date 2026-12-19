import copy
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

import leancat_cli

ROOT = Path(__file__).resolve().parent
CASE = ROOT / "evals/cases/cedar"


class ReviewTests(unittest.TestCase):
    def fixture(self):
        inputs, hashes = leancat_cli.load_inputs(CASE)
        plan = {
            "format": "leancat.plan.v1", "stage": "draft",
            "scope": "source_review_not_formal_proof", "source_sha256": hashes,
            "properties": [{
                "property": "An eligible withdrawal may succeed.",
                "why": "The written specification promises withdrawal.",
                "status": "contradicted_in_input",
                "evidence": [{"file": "transition.txt", "line": 6}],
                "assumptions": ["Synthetic model only."],
            }],
        }
        return inputs, hashes, plan

    def cmd(self, *parts):
        return subprocess.run([sys.executable, str(ROOT / "leancat_cli.py"), *map(str, parts)],
                              text=True, capture_output=True)

    def test_rejects_citation_outside_source(self):
        inputs, hashes, plan = self.fixture()
        for line in (0, 500, True):
            plan["properties"][0]["evidence"][0]["line"] = line
            with self.assertRaisesRegex(ValueError, "citation outside"):
                leancat_cli.check_plan(plan, inputs, hashes)

    def test_rejects_claimed_proven_status(self):
        inputs, hashes, plan = self.fixture()
        plan["properties"][0]["status"] = "proved"
        with self.assertRaisesRegex(ValueError, "invalid property"):
            leancat_cli.check_plan(plan, inputs, hashes)

    def test_model_input_requires_opt_in(self):
        run = self.cmd("plan", CASE)
        self.assertEqual(run.returncode, 2)
        self.assertIn("no submission made", run.stderr)

    def test_unknown_fixture_has_no_formal_result(self):
        _, hashes, _ = self.fixture()
        hashes["transition.txt"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "no trusted Lean fixture"):
            leancat_cli.prove_fixture(hashes, "plan")

    def test_queue_proof_requires_exact_spec_and_source(self):
        _, hashes = leancat_cli.load_inputs(ROOT / "evals/cases/quartz")
        hashes["spec.md"] = "0" * 64
        with patch("leancat_cli.subprocess.run") as run:
            with self.assertRaisesRegex(ValueError, "no trusted Lean fixture"):
                leancat_cli.prove_fixture(hashes, "approved")
            run.assert_not_called()

    def test_proof_evidence_reports_zero_axioms_and_rejects_sorry(self):
        _, hashes = leancat_cli.load_inputs(ROOT / "evals/cases/quartz")
        names = [name for name, _ in leancat_cli.FIXTURES[hashes["transition.txt"]][1]]
        output = "\n".join(f"'{name}' does not depend on any axioms" for name in names)
        with patch("leancat_cli.subprocess.run") as run:
            run.return_value = subprocess.CompletedProcess([], 0, stdout=output)
            result = leancat_cli.prove_fixture(hashes, "approved")
            self.assertEqual(result["implementation_link"], "not_established")
            self.assertTrue(all(t["axioms"] == [] for t in result["results"]))
            run.return_value.stdout = output.replace(
                "does not depend on any axioms", "depends on axioms: [sorryAx]", 1
            )
            with self.assertRaisesRegex(ValueError, "axiom evidence"):
                leancat_cli.prove_fixture(hashes, "approved")

    def test_rejects_symlink_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            (path / "spec.md").symlink_to(CASE / "spec.md")
            with self.assertRaisesRegex(ValueError, "without symlinks"):
                leancat_cli.load_inputs(path)

    def test_explicit_rust_source_selection_does_not_read_neighbors(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SPEC.md").write_text("Set the limit.")
            (root / "src").mkdir()
            (root / "src/lib.rs").write_text("pub const LIMIT: u16 = 100;")
            (root / "src/ignored.rs").write_text("do not include")
            inputs, hashes = leancat_cli.load_inputs(root, "SPEC.md", ["src/lib.rs"])
            self.assertEqual(set(inputs), {"SPEC.md", "src/lib.rs"})
            self.assertEqual(set(hashes), set(inputs))
            preview = self.cmd("inputs", root, "--spec", "SPEC.md", "--source", "src/lib.rs")
            self.assertEqual(preview.returncode, 0, preview.stderr)
            self.assertEqual(json.loads(preview.stdout),
                             {"sent_to_provider": False, "source_sha256": hashes})
            schema = leancat_cli.output_schema(inputs)
            self.assertNotIn("ignored.rs", json.dumps(schema))

    def test_rejects_implicit_hidden_absolute_and_linked_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SPEC.md").write_text("Set the limit.")
            (root / "real").mkdir()
            (root / "real/lib.rs").write_text("pub const LIMIT: u16 = 100;")
            (root / "linked").symlink_to(root / "real", target_is_directory=True)
            for invalid in ("linked/lib.rs", "real/../real/lib.rs", ".git/config.rs", "/private/lib.rs"):
                with self.subTest(invalid=invalid):
                    with self.assertRaises(ValueError):
                        leancat_cli.load_inputs(root, "SPEC.md", [invalid])

    def test_custom_plan_cannot_be_used_as_a_builtin_lean_proof(self):
        source = ROOT / "examples/anchor-limit"
        _, hashes = leancat_cli.load_inputs(source, "SPEC.md", ["src/lib.rs"])
        with self.assertRaisesRegex(ValueError, "no trusted Lean fixture"):
            # User-supplied sources never unlock the fixed formal model.
            leancat_cli.prove_fixture(hashes, "not-a-fixture")

    def test_approval_stops_stale_digest_and_changed_plan(self):
        inputs, hashes, plan = self.fixture()
        approved_hash = leancat_cli.check_plan(plan, inputs, hashes)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "review.json"
            receipt = Path(tmp) / "approval.json"
            path.write_text(json.dumps(plan))
            self.assertEqual(self.cmd("approve", path, CASE, "--digest", "wrong",
                                      "--out", receipt).returncode, 2)
            self.assertFalse(receipt.exists())
            self.assertEqual(self.cmd("approve", path, CASE, "--digest", approved_hash,
                                      "--out", receipt).returncode, 0)
            self.assertEqual(self.cmd("check-approval", path, CASE, receipt).returncode, 0)
            changed = copy.deepcopy(plan)
            changed["properties"][0]["property"] += " Or not."
            path.write_text(json.dumps(changed))
            self.assertEqual(self.cmd("check-approval", path, CASE, receipt).returncode, 2)
            denied = self.cmd("prove-fixture", path, CASE, receipt)
            self.assertEqual(denied.returncode, 2)
            self.assertIn("approval does not match", denied.stderr)
            path.write_text(json.dumps(plan))
            self.assertEqual(self.cmd("check-approval", path, ROOT / "evals/cases/marble",
                                      receipt).returncode, 2)


if __name__ == "__main__":
    unittest.main()

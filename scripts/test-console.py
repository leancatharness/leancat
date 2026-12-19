"""Integration test for the LEAN CAT terminal UI on macOS/Linux. Requires the local Lean toolchain."""
import errno
import fcntl
import struct
import termios
import os
import pty
import select
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

repo = Path(__file__).resolve().parent.parent
with tempfile.TemporaryDirectory(prefix="leancat-ui-test-") as s:
    root = Path(s)
    for name in ["leancat", "leancat_cli.py", "terminal_ui.py", "logo_pixels.py", "lean-toolchain"]:
        shutil.copy2(repo / name, root / name)
    for name in ["evals", "examples", "scripts", "src"]:
        shutil.copytree(repo / name, root / name)
    (root / ".leancat").mkdir()
    # Offline input, no Codex call. Use minimal synthetic plans with real source hashes.
    fixtures = {
        "cedar": ("2057428597569facd7a4d11f0f4f0221faa9a5fae5a60a8ea25473942190ee78",
                  "contradicted_in_input"),
        "marble": ("b435604d1d6ff903f66877f5debe9f0d30b87775a63f0c61a82948dd8cabe773",
                   "supported_in_input"),
    }
    import json
    for name, (sha, status) in fixtures.items():
        (root / ".leancat" / (name + ".json")).write_text(json.dumps({
            "format": "leancat.plan.v1", "stage": "draft", "scope": "source_review_not_formal_proof",
            "source_sha256": {"spec.md": "ea9749455cda64e2f97da0917daecebc8465b6e8e524c938d35e095df5480b47",
                              "transition.txt": sha},
            "properties": [{"property": "Eligible withdrawal succeeds.", "why": "Check the decision path.",
                            "status": status, "evidence": [{"file": "transition.txt", "line": 6}],
                            "assumptions": ["Synthetic input."]}],
        }))

    master, slave = pty.openpty()
    fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack('HHHH', 40, 90, 0, 0))
    env = {**os.environ, "TERM": "xterm-256color"}
    env.pop("NO_COLOR", None)
    p = subprocess.Popen(["./leancat"], cwd=root, stdin=slave, stdout=slave, stderr=slave, env=env)
    os.close(slave)

    def read_until(marker):
        buf = b""
        deadline = time.monotonic() + 15
        while marker not in buf and time.monotonic() < deadline:
            if select.select([master], [], [], .25)[0]:
                try:
                    data = os.read(master, 65536)
                except OSError as exc:
                    if exc.errno == errno.EIO:
                        break
                    raise
                if not data:
                    break
                buf += data
        if marker not in buf:
            raise AssertionError(buf.decode(errors="replace"))
        return buf

    blank_prompt = "leancat › ".encode()
    prompt = "leancat/cedar › ".encode()
    try:
        launch_view = read_until(blank_prompt)
        assert b"\x1b[" in launch_view and b"\x1b[48;5;221m" in launch_view and b"Code Audits / LEAN 4" in launch_view
        assert "▀".encode() * 3 in launch_view
        assert b"CONTRADICTED" not in launch_view
        os.write(master, b"/case cedar\n")
        view = read_until(prompt)
        assert b"CONTRADICTED" in view
        os.write(master, b"/evidence 1\n")
        assert b"transition.txt:6" in read_until(prompt)
        os.write(master, b"/prove\n")
        assert b"locked" in read_until(prompt)
        os.write(master, b"/review\n")
        read_until(b"Type REVIEW")
        os.write(master, b"NO\n")
        assert b"Nothing sent" in read_until(prompt)
        os.write(master, b"/approve\n")
        read_until(b"Type APPROVE")
        os.write(master, b"NO\n")
        assert b"No approval recorded" in read_until(prompt)
        os.write(master, b"/approve\n")
        read_until(b"Type APPROVE")
        os.write(master, b"APPROVE\n")
        assert b"Approval saved" in read_until(prompt)
        os.write(master, b"/prove\n")
        result = read_until(prompt)
        assert b"An eligible request cannot succeed" in result, result.decode(errors="replace")
        os.write(master, b"/status\n")
        assert b"LEAN checked" in read_until(prompt)
        os.write(master, b"/case marble\n")
        view = read_until("leancat/marble › ".encode())
        assert b"MARBLE" in view and b"APPROVAL pending" in view
        os.write(master, b"/quit\n")
        assert p.wait(5) == 0
    finally:
        os.close(master)
        if p.poll() is None:
            p.kill()
    print("TTY: color, evidence, refusal, approval, Lean, case switch and quit passed.")

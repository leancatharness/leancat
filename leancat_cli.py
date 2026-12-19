#!/usr/bin/env python3
"""LEAN CAT CLI entrypoint & backward-compatible shim over src/leancat."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SRC_DIR = ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from leancat.cli import (  # noqa: E402
    CASE_NAMES,
    FIELDS,
    FIXTURES,
    MAX_BYTES,
    MODELS,
    NAMES,
    SOURCE_SPECS,
    STATUS,
    check_plan,
    codex_executable,
    console,
    digest,
    fingerprint,
    load_inputs,
    main,
    make_approval,
    model_review,
    object_schema,
    output_schema,
    read_json,
    select_sources,
    selected_file,
    validate,
    write_json,
)
from leancat.verify import prove_fixture as _prove_fixture  # noqa: E402


def prove_fixture(hashes, plan_sha):
    return _prove_fixture(hashes, plan_sha, runner=subprocess.run)


__all__ = [
    "CASE_NAMES",
    "FIELDS",
    "FIXTURES",
    "MAX_BYTES",
    "MODELS",
    "NAMES",
    "ROOT",
    "SOURCE_SPECS",
    "STATUS",
    "check_plan",
    "codex_executable",
    "console",
    "digest",
    "fingerprint",
    "load_inputs",
    "main",
    "make_approval",
    "model_review",
    "object_schema",
    "output_schema",
    "prove_fixture",
    "read_json",
    "select_sources",
    "selected_file",
    "subprocess",
    "validate",
    "write_json",
]

if __name__ == "__main__":
    sys.exit(main())

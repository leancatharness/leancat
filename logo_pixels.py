"""Backward-compatible root shim re-exporting leancat.logo_pixels."""
from __future__ import annotations

import sys
from pathlib import Path

_SRC = str(Path(__file__).resolve().parent / "src")
if _SRC not in sys.path:
    sys.path.insert(0, _SRC)

from leancat.logo_pixels import ART, PALETTE  # noqa: E402

__all__ = ["ART", "PALETTE"]

"""Backward-compatible root shim re-exporting leancat.terminal_ui."""
from __future__ import annotations

import sys
from pathlib import Path

_SRC = str(Path(__file__).resolve().parent / "src")
if _SRC not in sys.path:
    sys.path.insert(0, _SRC)

from leancat.terminal_ui import (  # noqa: E402
    ART,
    BADGES,
    BRAND_NAME,
    INK,
    LETTER,
    PALETTE,
    RESULTS,
    XTERM_LOGO,
    View,
    pixel_mark,
    safe,
    wordmark,
)

__all__ = [
    "ART",
    "BADGES",
    "BRAND_NAME",
    "INK",
    "LETTER",
    "PALETTE",
    "RESULTS",
    "XTERM_LOGO",
    "View",
    "pixel_mark",
    "safe",
    "wordmark",
]

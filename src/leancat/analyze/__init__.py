"""Solana Rust and Anchor static analysis and Program IR."""
from leancat.analyze.workspace_graph import (
    build_workspace_graph,
    enrich_ir_with_cross_file_guards,
    run_cross_file_detectors,
)

__all__ = [
    "build_workspace_graph",
    "enrich_ir_with_cross_file_guards",
    "run_cross_file_detectors",
]

"""Allow running LEAN CAT via `python3 -m leancat`."""
import sys

from leancat.cli import main

if __name__ == "__main__":
    sys.exit(main())

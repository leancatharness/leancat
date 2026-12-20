#!/bin/sh
set -eu

REPO_URL="https://github.com/leancatharness/leancat.git"
PREFIX="${HOME}/.local"
PREFIX_EXPLICIT=0
FROM_LOCAL=""

usage() {
  cat <<'EOF'
LEAN CAT Installer (macOS / Linux)

Usage:
  install.sh [OPTIONS]

Options:
  --from-local DIR   Install from a local LEAN CAT checkout instead of GitHub
  --prefix DIR       Installation prefix for isolated venv/bin (default: ~/.local)
  -h, --help         Show this help message and exit

Installation strategy:
  1. Prefers `uv tool install` when `uv` is available
  2. Falls back to `pipx install` when `pipx` is available
  3. Falls back to an isolated venv at <prefix>/share/leancat/venv
     symlinked into <prefix>/bin/leancat (requires Python 3.9+)
EOF
}

while [ "$#" -gt 0 ]; do
  case "$1" in
    --from-local)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        printf 'leancat-install: error: --from-local requires a directory argument\n' >&2
        exit 2
      fi
      FROM_LOCAL="$2"
      shift 2
      ;;
    --from-local=*)
      FROM_LOCAL="${1#--from-local=}"
      if [ -z "$FROM_LOCAL" ]; then
        printf 'leancat-install: error: --from-local requires a directory argument\n' >&2
        exit 2
      fi
      shift
      ;;
    --prefix)
      if [ "$#" -lt 2 ] || [ -z "$2" ]; then
        printf 'leancat-install: error: --prefix requires a directory argument\n' >&2
        exit 2
      fi
      PREFIX="$2"
      PREFIX_EXPLICIT=1
      shift 2
      ;;
    --prefix=*)
      PREFIX="${1#--prefix=}"
      if [ -z "$PREFIX" ]; then
        printf 'leancat-install: error: --prefix requires a directory argument\n' >&2
        exit 2
      fi
      PREFIX_EXPLICIT=1
      shift
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      printf 'leancat-install: error: unknown option: %s\n' "$1" >&2
      usage >&2
      exit 2
      ;;
  esac
done

if [ -n "$FROM_LOCAL" ]; then
  if [ ! -d "$FROM_LOCAL" ]; then
    printf 'leancat-install: error: local directory not found: %s\n' "$FROM_LOCAL" >&2
    exit 1
  fi
  if [ ! -f "$FROM_LOCAL/pyproject.toml" ]; then
    printf 'leancat-install: error: pyproject.toml not found in: %s\n' "$FROM_LOCAL" >&2
    exit 1
  fi
  SOURCE_SPEC="$(cd -- "$FROM_LOCAL" && pwd)"
else
  SOURCE_SPEC="git+${REPO_URL}"
fi

BIN_DIR="${PREFIX}/bin"
VENV_DIR="${PREFIX}/share/leancat/venv"

ensure_path_hint() {
  target_bin="$1"
  case ":${PATH:-}:" in
    *":${target_bin}:"*) ;;
    *)
      escaped_bin="$(printf '%s' "$target_bin" | sed "s/'/'\\\\''/g")"
      printf '\nNote: %s is not on your PATH. Add it with:\n' "$target_bin"
      printf "  export PATH='%s':\"\$PATH\"\n" "$escaped_bin"
      ;;
  esac
}

if command -v uv >/dev/null 2>&1; then
  printf 'Installing LEAN CAT with uv tool...\n'
  if [ "$PREFIX_EXPLICIT" -eq 1 ]; then
    mkdir -p -- "$BIN_DIR" "$PREFIX/share/leancat/uv-tools"
    UV_TOOL_DIR="$PREFIX/share/leancat/uv-tools" UV_TOOL_BIN_DIR="$BIN_DIR" uv tool install --force "$SOURCE_SPEC"
    ensure_path_hint "$BIN_DIR"
  else
    uv tool install --force "$SOURCE_SPEC"
  fi
  printf 'LEAN CAT installed successfully via uv.\n'
  exit 0
fi

if command -v pipx >/dev/null 2>&1; then
  printf 'Installing LEAN CAT with pipx...\n'
  if [ "$PREFIX_EXPLICIT" -eq 1 ]; then
    mkdir -p -- "$BIN_DIR"
    PIPX_BIN_DIR="$BIN_DIR" pipx install --force "$SOURCE_SPEC"
    ensure_path_hint "$BIN_DIR"
  else
    pipx install --force "$SOURCE_SPEC"
  fi
  printf 'LEAN CAT installed successfully via pipx.\n'
  exit 0
fi

if ! command -v python3 >/dev/null 2>&1; then
  printf 'leancat-install: error: python3 (3.9+) is required when neither uv nor pipx is installed.\n' >&2
  exit 1
fi

if ! python3 -I -c 'import sys; sys.exit(0 if sys.version_info >= (3, 9) else 1)'; then
  printf 'leancat-install: error: Python 3.9 or newer is required.\n' >&2
  exit 1
fi

if [ -L "$VENV_DIR" ]; then
  printf 'leancat-install: error: refusing to install into symlinked venv path: %s\n' "$VENV_DIR" >&2
  exit 1
fi

printf 'Installing LEAN CAT into isolated virtual environment (%s)...\n' "$VENV_DIR"
mkdir -p -- "$(dirname -- "$VENV_DIR")" "$BIN_DIR"

if [ ! -x "${VENV_DIR}/bin/python" ]; then
  python3 -m venv "$VENV_DIR"
fi

"${VENV_DIR}/bin/python" -m pip install --upgrade --quiet "$SOURCE_SPEC"
ln -sf -- "${VENV_DIR}/bin/leancat" "${BIN_DIR}/leancat"

printf 'LEAN CAT installed to %s/leancat\n' "$BIN_DIR"
ensure_path_hint "$BIN_DIR"

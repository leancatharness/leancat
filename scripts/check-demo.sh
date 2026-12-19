#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
if ! command -v elan >/dev/null 2>&1; then
  PATH="$HOME/.elan/bin:$PATH"
  export PATH
fi
toolchain=$(cat lean-toolchain)
# Resolve and run only a preinstalled version; this demo should not fetch a toolchain.
if ! elan toolchain list | awk '{print $1}' | grep -Fxq "$toolchain"; then
  printf 'Required Lean toolchain is not installed: %s\n' "$toolchain" >&2
  exit 1
fi
case "${1:-vault}" in
  vault) model=examples/vault/Vault.lean ;;
  queue) model=examples/queue/Queue.lean ;;
  *) printf 'Unknown built-in Lean fixture.\n' >&2; exit 2 ;;
esac
elan run "$toolchain" lean -DwarningAsError=true "$model"

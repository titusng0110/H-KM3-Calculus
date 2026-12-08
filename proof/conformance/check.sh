#!/bin/sh
set -eu

script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
proof_dir=$(CDPATH= cd -- "$script_dir/.." && pwd)
repo_dir=$(CDPATH= cd -- "$proof_dir/.." && pwd)
temporary_dir=$(mktemp -d "${TMPDIR:-/tmp}/hkm3-conformance.XXXXXX")
trap 'rm -rf "$temporary_dir"' EXIT HUP INT TERM

if command -v runghc >/dev/null 2>&1; then
  runghc_command=runghc
elif [ -x "$HOME/.ghcup/bin/runghc" ]; then
  runghc_command="$HOME/.ghcup/bin/runghc"
else
  printf '%s\n' 'runghc was not found; install GHC or add it to PATH.' >&2
  exit 1
fi

"$runghc_command" -i"$repo_dir/frontend/src" "$script_dir/HaskellMain.hs" > "$temporary_dir/haskell.out"
(cd "$proof_dir" && lake env lean --run "$script_dir/LeanMain.lean") > "$temporary_dir/lean.out"
diff -u "$temporary_dir/haskell.out" "$temporary_dir/lean.out"
printf '%s\n' 'Matched 20,000 query/error-category results across 5,000 generated contexts.'

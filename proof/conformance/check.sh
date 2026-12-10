#!/bin/sh
set -eu

structured=${1:-50000}
random=${2:-$structured}
for count in "$structured" "$random"; do
  case "$count" in
    ''|*[!0-9]*|0[0-9]*) printf '%s\n' 'Supply nonnegative decimal scenario counts.' >&2; exit 1 ;;
  esac
done
count=$((structured + random))
if [ "$count" -le 0 ]; then
  printf '%s\n' 'Supply at least one scenario.' >&2
  exit 1
fi
seed=${3:-$(od -An -N4 -tu4 /dev/urandom | tr -d '[:space:]')}

proof_dir=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
repo_dir=$(CDPATH= cd -- "$proof_dir/.." && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/hmc-conformance.XXXXXX")
trap 'rm -rf "$scratch"' EXIT HUP INT TERM

printf 'Conformance cases: %s structured, %s randomized. Random seed: %s\n' "$structured" "$random" "$seed"
ghc -O1 -Wall -Werror -i"$repo_dir/frontend/src" -i"$proof_dir/conformance" -outputdir "$scratch" \
  -o "$scratch/haskell-conformance" "$proof_dir/conformance/HaskellMain.hs"
(cd "$proof_dir" && lake build hmc-conformance)
"$scratch/haskell-conformance" "$structured" "$random" "$seed" > "$scratch/cases.jsonl"
"$proof_dir/.lake/build/bin/hmc-conformance" "$count" < "$scratch/cases.jsonl"

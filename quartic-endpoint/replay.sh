#!/usr/bin/env bash
set -euo pipefail
proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ $# != 1 ]]; then
  echo 'Usage: bash replay.sh /path/to/mathlib4-v4.19.0' >&2
  exit 2
fi
cd "$1"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathlib_path"
lean --version
lean --trust=0 --root="$proof_dir" -o "$out/QuarticData.olean" "$proof_dir/QuarticData.lean"
lean --trust=0 --root="$proof_dir" -o "$out/QuarticProof.olean" "$proof_dir/QuarticProof.lean"

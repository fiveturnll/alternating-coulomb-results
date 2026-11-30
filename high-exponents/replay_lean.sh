#!/usr/bin/env bash
set -euo pipefail
if [[ $# -ne 1 ]]; then
  echo 'Pass the local path of a mathlib4 v4.19.0 checkout with its cache installed.' >&2
  exit 2
fi
proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib_dir=$(cd -- "$1" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
cd "$mathlib_dir"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
lean --version
for module in ChainData ChainArithmetic ChainReal ChainObstruction; do
  echo "$module"
  lean --trust=0 --root="$proof_dir" -o "$build_dir/$module.olean" "$proof_dir/$module.lean"
done

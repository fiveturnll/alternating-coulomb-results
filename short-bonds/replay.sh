#!/usr/bin/env bash
set -euo pipefail
proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
mathlib_dir=$(cd -- "${1:?Pass a mathlib4 v4.19.0 checkout with its cache installed.}" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
cd "$mathlib_dir"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
lean --version
for mod in ShortData ShortBonds; do
  lean --trust=0 --root="$proof_dir" -o "$build_dir/$mod.olean" "$proof_dir/$mod.lean"
done

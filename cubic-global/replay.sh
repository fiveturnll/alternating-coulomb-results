#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 1 ]]; then
    echo 'Pass a mathlib4 v4.19.0 checkout with its cache installed.' >&2
    exit 2
fi
proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
chain_dir=$(cd -- "$proof_dir/../inverse-square" && pwd)
mathlib_dir=$(cd -- "$1" && pwd)
build_dir=$(mktemp -d)
trap 'rm -rf -- "$build_dir"' EXIT
mkdir -p "$build_dir/CoulombChain"
cd "$mathlib_dir"
mathlib_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$build_dir:$mathlib_path"
lean --version
for module in Cell Series Density Order Positions CoulombConstant SharperBound FourImages FourGeometry TwoShape FourThreshold GlobalPairs OddInterpolation LocalRemainder GlobalGeometry; do
    echo "CoulombChain.$module"
    lean --trust=0 --root="$chain_dir" -o "$build_dir/CoulombChain/$module.olean" "$chain_dir/CoulombChain/$module.lean"
done
for module in CubicCharts CubicBounds CubicForce CubicObstruction CubicCharge CubicCell; do
    echo "$module"
    lean --trust=0 --root="$proof_dir" -o "$build_dir/$module.olean" "$proof_dir/$module.lean"
done

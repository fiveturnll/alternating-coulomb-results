#!/usr/bin/env bash
set -euo pipefail
proof_dir=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$proof_dir"
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export OPENBLAS_NUM_THREADS=1
case ${1:-quick} in
  quick)
    for proof in sublattice compact_exact interaction_graph separated_clusters resolvent frozen_witness; do
      python3 "$proof.py"
    done
    python3 odd_open.py 3 5
    python3 -c 'from audit_isolated import coordinates; coordinates()'
    ;;
  odd)
    build_dir=$(mktemp -d)
    trap 'rm -rf -- "$build_dir"' EXIT
    "${CXX:-c++}" -O2 -std=c++17 -Wall -Wextra -pedantic odd_integer.cpp -lgmpxx -lgmp -o "$build_dir/odd"
    "$build_dir/odd"
    ;;
  certificates)
    for proof in bridge packet_surface verify_packets isolated_gaps triple_gaps quadruple_gaps medium_runs long_finite_runs; do
      python3 "$proof.py"
    done
    ;;
  audits)
    for proof in check_clusters audit_surfaces audit_isolated audit_triple audit_quadruple audit_medium_runs audit_long_finite_runs; do
      python3 "$proof.py"
    done
    ;;
  lean)
    mathlib_dir=$(cd -- "${2:?Supply the mathlib4 v4.19.0 checkout.}" && pwd)
    cd "$mathlib_dir"
    lean --version
    for proof in KernelVariance AlternatingEnds CollarParity TripleDebit; do
      lake env lean --trust=0 --root="$proof_dir" "$proof_dir/$proof.lean"
    done
    ;;
  *)
    printf 'Usage: bash replay.sh {quick|odd|certificates|audits|lean MATHLIB}\n' >&2
    exit 2
    ;;
esac

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 sparse.py
python3 finite_cover.py --marks 2 --periods 4 6 8 10 --output pairs.json
python3 finite_cover.py --marks 3 --periods 4 6 8 10 12 14 16 --output triples.json
python3 finite_cover.py --marks 4 --periods 6 8 10 --output four.json
python3 finite_cover.py --marks 5 --periods 6 --output six_all.json
c++ -O3 -std=c++17 finite_fast.cpp -o finite_fast
for n in 12 14 16 18
do
    ./finite_fast 4 "$n" > "f4_${n}.json"
done
./finite_fast 7 8 > n8all.json
python3 audit.py
python3 make_lean.py
c++ -O3 -std=c++17 replay.cpp -o replay
./replay all > replay_verified.csv
cmp replay_verified.csv replay_expected.csv
lean -t0 Sparse.lean
lean -t0 Pairs.lean

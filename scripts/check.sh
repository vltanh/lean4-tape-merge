#!/usr/bin/env bash
# Check the arithmetic separately from Lean and reproduce the finite trees.
set -euo pipefail
cd "$(dirname "$0")/.."
scratch="$HOME/.local/state/agent-scratch/tape-merge"
mkdir -p "$scratch"
work=$(mktemp -d -p "$scratch" deductions.XXXXXXXX)
export TMPDIR="$work" PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
g++ -std=c++17 -fsyntax-only research/paired/search/*.cpp
mkdir "$work/factor"
cp research/factor/{check.py,references.py,tables.txt} "$work/factor/"
python3 research/factor/check.py
python3 "$work/factor/references.py"
for index in references.txt reversals.txt; do
  cmp "research/factor/$index" "$work/factor/$index"
done
python3 scripts/nine.py --seven --check
python3 scripts/nine.py --check
bash research/hand/verify.sh

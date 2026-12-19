#!/usr/bin/env bash
# Run from any directory. All generated files go into a temporary workspace.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
scratch="$HOME/.local/state/agent-scratch/tape-merge"
mkdir -p "$scratch"
work=$(mktemp -d -p "$scratch" verification.XXXXXXXX)
export TMPDIR="$work"
mkdir "$work/paired" "$work/hand"
cp -R "$root/paired/." "$work/paired/"
printf 'Verification directory %s\n' "$work"
cp "$root/hand/weights.txt" "$work/hand/"
cd "$work/paired"
for f in small.dat base.dat; do
  if [[ ! -f "$f" ]]; then xz -dc "$f.xz" > "$f"; fi
done
sha256sum -c SHA256SUMS
compile() { g++ -std=c++17 -O3 -Wall -Wextra -pedantic "$1" -o "$2"; }
compile check.cpp run_check
./run_check | tee first.log
cmp first.log results.txt
compile audit.cpp run_audit
./run_audit | tee second.log
cmp second.log audit.txt
compile "$root/hand/verify.cpp" verify
./verify
./verify --derive | cmp - ../hand/weights.txt
echo "All weights reproduced."
python3 "$root/hand/audit.py"

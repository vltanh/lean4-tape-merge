#!/usr/bin/env bash
# Run from the archive root with bash search/generate.sh
set -eu
root=$(pwd)
scratch="$HOME/.local/state/agent-scratch/tape-merge"
mkdir -p "$scratch"
work=$(mktemp -d -p "$scratch" search.XXXXXXXX)
export TMPDIR="$work"
printf 'Search directory %s\n' "$work"
cd "$work"
for f in more twod period; do
    g++ -O3 -std=c++17 "$root/search/$f.cpp" -o "$f"
done
echo 'Computing local values'
./more 50 84 17 29 more.bin > local.log
echo 'Computing boundary values'
./twod 4194303 55 t1c.bin > states.log
echo 'Searching for periodic bounds'
./period 4194303 8 13 4 26 55 t1c.bin period.bin
python3 "$root/search/export.py"
for file in small.dat base.dat table.txt; do
    cmp "$file" "$root/$file"
done
echo 'The search reproduces the certificate.'

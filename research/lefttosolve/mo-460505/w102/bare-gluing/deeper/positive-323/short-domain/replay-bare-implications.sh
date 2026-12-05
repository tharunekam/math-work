#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
work_dir="${1:?Pass a writable, executable temporary directory.}"
mkdir -p "$work_dir"
work_dir="$(cd "$work_dir" && pwd)"
parent_record="${2:-$source_dir/../nonvector-plane-1/first-census.json}"
export PYTHONDONTWRITEBYTECODE=1
cd "$source_dir"
bash replay-bare-symmetric.sh "$work_dir"
python export-verified-groups.py --work "$work_dir" --bin-dir "$work_dir/class-tools"
python prepare-implications.py --output "$work_dir/triples.txt"
python prepare-p1-implications.py --p1 "$parent_record" --output "$work_dir/point-implications.txt"
"${CXX:-g++}" -O3 -std=c++17 bare-implication.cpp -o "$work_dir/implications"
"$work_dir/implications" "$work_dir/export.groups" "$work_dir/export.bin" \
    "$work_dir/triples.txt" "$work_dir/steps.txt" "$work_dir/point-implications.txt"
python verify-implication-steps.py --groups "$work_dir/export.groups" --initial "$work_dir/export.bin" \
    --steps "$work_dir/steps.txt" --expected "$work_dir/steps.txt.bin" --p1-record "$parent_record"
python verify-incidence-delta.py --verified-memberships "$work_dir/steps.txt.bin" \
    --report implication-forbidden-sums.json --witnesses implication-line-witnesses.json \
    --prior nonvector-forbidden-sums.json --prior bose-forbidden-sums.json \
    --prior pencil-forbidden-sums.json --prior symmetric-forbidden-sums.json

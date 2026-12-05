#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
work_dir="${1:?Pass a writable, executable working directory.}"
mkdir -p "$work_dir"
work_dir="$(cd "$work_dir" && pwd)"
parent_record="${2:-$source_dir/../nonvector-plane-1/first-census.json}"
cd "$source_dir"
export PYTHONDONTWRITEBYTECODE=1
bash replay-bare-implications.sh "$work_dir" "$parent_record"
python prepare-period-input.py --work "$work_dir/periods"
python prepare-fixed-planes.py --output "$work_dir/periods/subsets.txt"
"${CXX:-g++}" -O3 -std=c++17 class-periods.cpp -o "$work_dir/class-periods"
"$work_dir/class-periods" "$work_dir/export.groups" "$work_dir/steps.txt.bin" "$work_dir/periods/combined.mask" "$work_dir/periods/geometry.txt" "$work_dir/periods/steps.txt"
python verify-class-periods.py --groups "$work_dir/export.groups" --initial "$work_dir/steps.txt.bin" --steps "$work_dir/periods/steps.txt" --expected "$work_dir/periods/steps.txt.bin"
"${CXX:-g++}" -O3 -std=c++17 class-distinct-planes.cpp -o "$work_dir/class-distinct"
"$work_dir/class-distinct" "$work_dir/export.groups" "$work_dir/periods/steps.txt.bin" "$work_dir/periods/combined.mask" "$work_dir/periods/geometry.txt" "$work_dir/periods/subsets.txt" "$work_dir/periods/intersections.txt"
python verify-class-distinct.py --groups "$work_dir/export.groups" --initial "$work_dir/periods/steps.txt.bin" --steps "$work_dir/periods/intersections.txt" --expected "$work_dir/periods/intersections.txt.bin" --subsets "$work_dir/periods/subsets.txt"
python verify-incidence-delta.py --verified-memberships "$work_dir/periods/intersections.txt.bin" --report conditional-forbidden-sums.json --witnesses conditional-line-witnesses.json --prior nonvector-forbidden-sums.json --prior bose-forbidden-sums.json --prior pencil-forbidden-sums.json --prior symmetric-forbidden-sums.json --prior implication-forbidden-sums.json --prior peer-singleton-delta.json
python verify-conditional-lines.py --groups "$work_dir/export.groups" --states "$work_dir/periods/intersections.txt.bin"
python verify-signed-plane-obstructions.py

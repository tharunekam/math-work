#!/usr/bin/env bash
set -euo pipefail
source_dir="$(cd "$(dirname "$0")" && pwd)"
work_dir="${1:?Pass the path of a temporary working directory}"
mkdir -p "$work_dir"
work_dir="$(cd "$work_dir" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
cd "$source_dir"
python verify-bare-plane-relations.py
python verify-nonvector-fragments.py
python prove-merged-unary.py
python verify-nonvector-sums.py
python verify-bose-forbidden.py
python verify-pencil-sums.py
python verify-pencil-short.py
python prepare-global-incidence.py --input "$work_dir/physical.txt"
"${CXX:-g++}" -O2 -std=c++17 global-incidence.cpp -o "$work_dir/discover"
"$work_dir/discover" "$work_dir/physical.txt" "$work_dir/tableau"
python audit-incidence-input.py --input "$work_dir/physical.txt" --audit-input "$work_dir/independent.txt"
"${CXX:-g++}" -O2 -std=c++17 audit-global-incidence.cpp -o "$work_dir/audit"
"$work_dir/audit" "$work_dir/independent.txt" "$work_dir/tableau.bin"
python verify-symmetric-sums.py --verified-memberships "$work_dir/tableau.bin"

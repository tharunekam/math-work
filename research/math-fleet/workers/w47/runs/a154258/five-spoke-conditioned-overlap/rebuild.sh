#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# Reproduce the original support, rank and private-digit data from exact sources.
# Requirements: Python 3.11+, NumPy and SymPy.
python3 support_receipts.py | tee support_receipts.log
python3 rank_generator.py | tee rank_generator.log
python3 conditional.py | tee conditional.log
python3 replay.py | tee w47-prior-replay.log
python3 verify.py | tee w47-prior-verify.log
python3 overlap.py | tee overlap.log
python3 verify_overlap.py | tee verify_overlap.log
# The original archive RESEARCH.md has not been copied verbatim, but RECOVERY.md
# summarizes its exact proof. Validate every generated/copyable original member.
grep -v '  RESEARCH.md$' original-SHA256SUMS | sha256sum -c -
python3 split_rank_refined.py | tee split_rank_refined.log
python3 verify_split_refined.py | tee verify_split_refined.log
sha256sum -c split-rank-SHA256SUMS

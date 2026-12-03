#!/usr/bin/env bash
set -euo pipefail
source /workspace/scratch/4b675341ef51/lean-runtime/env.sh
export LEAN_NUM_THREADS=1
python3 /workspace/scratch/4b675341ef51/progress/resume-20261130T0402/erdos-charge-stage/prepare_imports.py
cd /workspace/scratch/4b675341ef51/lean-runtime/formal-conjectures
timeout "${1:-1200}" lake build OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H1_R1

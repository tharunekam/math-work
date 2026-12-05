#!/usr/bin/env bash
# Argument 1 is the directory containing weighted-core.cpp and b2000/.
set -euo pipefail
audit_dir=$(cd "$(dirname "$0")" && pwd)
source_dir=$(cd "$1" && pwd)
run_dir=$(mktemp -d)
trap 'rm -rf -- "$run_dir"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 "$audit_dir/check_step.py" > "$run_dir/step.json"
cmp "$run_dir/step.json" "$audit_dir/step-bound.json"
python3 "$audit_dir/independent_peel.py" "$source_dir/b2000/refined.json" > "$run_dir/peel.json"
cmp "$run_dir/peel.json" "$audit_dir/peel-independent.json"
python3 "$audit_dir/check_lift_edges.py" > "$run_dir/edges.json"
cmp "$run_dir/edges.json" "$audit_dir/lift-edges.json"
c++ -std=c++17 -O2 -I "$source_dir" "$audit_dir/threshold_cases.cpp" -o "$run_dir/threshold"
"$run_dir/threshold" > "$run_dir/cases.json"
cmp "$run_dir/cases.json" "$audit_dir/threshold-cases.json"
python3 "$audit_dir/emit_trace.py" "$source_dir/weighted-core.cpp" "$run_dir/instrumented.cpp"
c++ -std=c++17 -O2 "$run_dir/instrumented.cpp" -o "$run_dir/emit"
for parity in 0 1; do
    trace="$run_dir/core-$parity.bin"
    WAUD_TRACE="$trace" "$run_dir/emit" 32768 "$parity" 47 "$source_dir/b2000/refined-core.txt" 100000000 32 > "$run_dir/producer-$parity.log"
    if [[ $parity == 0 ]]; then reference=even; else reference=odd; fi
    cmp "$run_dir/producer-$parity.log" "$source_dir/b2000/$reference.log"
    python3 "$audit_dir/verify_trace.py" "$trace" "$source_dir/b2000/refined.json" "$parity" > "$run_dir/verified-$parity.json"
    cmp "$run_dir/verified-$parity.json" "$audit_dir/core-$parity.json"
done
echo "Both noncover trees, all group costs, and edge tests passed."

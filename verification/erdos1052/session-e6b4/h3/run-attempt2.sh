#!/usr/bin/env bash
set -uo pipefail

root=/workspace/scratch/dd202452f937
result="$root/e6b4/h3/attempt2"
target='proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean'
export PATH="$root/runtime/lean-4.33.1-linux/bin:$PATH"
export OMA_FC="$root/formal" OMA_CHECK_GIT_SOURCE=1

trap 'runner_rc=$?; printf "%d\n" "$runner_rc" > "$result/runner-exit-code.txt"; date -u +%FT%TZ > "$result/runner-finished-utc.txt"' EXIT
test -s "$result/source-binding.json" || exit 90
test ! -e "$result/started-utc.txt" || exit 91
date -u +%FT%TZ > "$result/started-utc.txt"
printf '%d\n' "$$" > "$result/runner-pid.txt"
printf 'OMA_FC=%q OMA_CHECK_GIT_SOURCE=1 python3 -I %q %q bash tools/check.sh %q %q\n' "$OMA_FC" "$root/e6b4/h3/run-timed-checker.py" "$result" "$target" "$result/verdict.json" > "$result/command.txt"
cd "$root/official" || exit 92
printf 'H3 attempt2 started %s; wrapper PID %s\n' "$(cat "$result/started-utc.txt")" "$$"

python3 -I "$root/e6b4/h3/run-timed-checker.py" "$result" bash tools/check.sh "$target" "$result/verdict.json" > "$result/checker.stdout" 2> "$result/checker.stderr"
checker_rc=$?
printf '%d\n' "$checker_rc" > "$result/exit-code.txt"
date -u +%FT%TZ > "$result/finished-utc.txt"
printf 'H3 stock checker exited %d at %s\n' "$checker_rc" "$(cat "$result/finished-utc.txt")"
python3 -I "$root/e6b4/h3/validate-attempt2.py"
validation_rc=$?
if [ "$checker_rc" -ne 0 ]; then exit "$checker_rc"; fi
exit "$validation_rc"

#!/usr/bin/env bash
# Logging only; POSIX paths and Python are used without compatibility overrides. The stock checker is untouched.
set -uo pipefail
candidate=$1
formal=$2
target=$3
out=$4
mkdir -p "$out"
export OMA_FC="$formal"
cd "$candidate" || exit 2
exec 3>"$out/stock.xtrace.log"
export BASH_XTRACEFD=3
export PS4='+ '
# Xtrace records the complete variables containing stock's compiler/build output.
# No timeout, Lean executable, statement guard, or checker function is replaced.
bash -x tools/check.sh "$target" "$out/verdict.json" \
  >"$out/stock.stdout.log" 2>"$out/stock.stderr.log"
rc=$?
printf '%s\n' "$rc" >"$out/check.exit"
exit "$rc"

#!/usr/bin/env bash
set -euo pipefail

export PATH="$RUNNER_TEMP/lean-4.33.1-linux/bin:$PATH"
group=$1
for path in "$SOURCE_DIR"/*.lean; do
  name=$(basename "$path" .lean)
  case "$group:$name" in
    short:OptimalEightCore) continue ;;
    enumeration:OptimalEightCore) ;;
    enumeration:*) continue ;;
  esac
  echo "lake env lean --json -DautoImplicit=false $name.lean" > "results/$name.command"
  rc=0
  (cd formal && lake env lean --json -DautoImplicit=false "$name.lean") > "results/$name.jsonl" 2> "results/$name.stderr" || rc=$?
  echo "$rc" > "results/$name.exit"
  cat "results/$name.jsonl" "results/$name.stderr"
done

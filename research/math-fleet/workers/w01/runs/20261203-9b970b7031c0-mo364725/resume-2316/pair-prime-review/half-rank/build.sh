#!/usr/bin/env bash
set -u
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
for module in "$@"; do
  while true; do
    stamp=$(date -u +%FT%TZ)
    bash ./run-lean.sh -o "$module.olean" "$module.lean" > "$module.log" 2>&1
    rc=$?
    echo "$stamp $module $rc" >> attempts.txt
    if [[ $rc == 75 ]]; then sleep 20; continue; fi
    echo "$rc" > "$module.exit"
    cat "$module.log"
    if [[ $rc != 0 ]]; then exit "$rc"; fi
    break
  done
done

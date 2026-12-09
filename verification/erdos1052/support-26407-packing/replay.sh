#!/usr/bin/env bash
set -euo pipefail
bundle="$(git rev-parse --show-toplevel)/verification/erdos1052/support-26407-packing/session-6f07"
output="${1:-$(mktemp -d)}"
echo "Lean receipts will be written to $output"
exec python3 "$bundle/replay_snapshot.py" "$bundle/final-sources.tar.gz" "$output"

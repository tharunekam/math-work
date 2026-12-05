#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra check-packed.cpp -o "$out/check"
for parity in 0 1; do
  first="480-$parity-input.json"
  conditioned="480-$parity-conditioned.json"
  python3 audit-fibers.py --deletions-only "$first"
  python3 verify-conditioned.py "$first" "$conditioned"
  python3 - "$first" "$conditioned" "$out/reduced.json" <<'PY'
import json
import sys
from pathlib import Path
start, second, destination = map(Path,sys.argv[1:])
first,extra = map(lambda p: json.loads(p.read_text()),[start,second])
first["core"] = [p for p,t in extra["core"]]
destination.write_text(json.dumps(first))
PY
  OPENBLAS_NUM_THREADS=1 python3 pack-core.py "$out/reduced.json" "$out/core.pack"
  "$out/check" "$out/core.pack" > "$out/check.json"
  cat "$out/check.json"
  python3 - "$out/check.json" "480-$parity-reduced-core.log" <<'PY'
import json,sys
from pathlib import Path
result,expected=[json.loads(Path(path).read_text()) for path in sys.argv[1:]]
assert result["feasible"] is False and result==expected
PY
done

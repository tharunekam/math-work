#!/usr/bin/env bash
set -euo pipefail
mkdir -p result canonical/proofs canonical/reductions
test "$(git -C evidence rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git -C canonical rev-parse HEAD)" = "$CANONICAL"
test "$(git -C canonical rev-parse HEAD:tools/check.sh)" = 86418813a1ec40ac6f59c89920c7201c5788af1a
test "$(git -C canonical rev-parse HEAD:reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.lean)" = 7c55faf79af5b591424c4fc75a9463b59bb2ccfa
test "$(git -C formal rev-parse HEAD)" = "$FORMAL"
(cd packet/files && sha256sum --check ../sha256.txt)
cp -a packet/files/reductions/. canonical/reductions/
cp -a packet/files/proofs/. canonical/proofs/
printf '%s\n' "$CANONICAL" "$FORMAL" "$MATHLIB" "$GITHUB_SHA" > result/revisions.txt
cp packet/sha256.txt result/source-sha256.txt
python3 -I - <<'PY'
import json
from pathlib import Path
manifest = json.loads(Path("packet/manifest.json").read_bytes())
roles = ("original problem", "distance five or greater", "distance six or greater")
selected = [next(row["path"] for row in manifest["files"] if row["role"] == role) for role in roles]
Path("result/selection.txt").write_text("\n".join(selected) + "\n", encoding="utf-8")
PY
(cd formal && lean --version) | tee result/lean-version.txt
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 result/lean-version.txt
(cd formal && lake exe cache get) >result/cache.log 2>&1
test "$(git -C formal/.lake/packages/mathlib rev-parse HEAD)" = "$MATHLIB"
while IFS= read -r file; do
  test -n "$file" || continue
  tag=$(basename "$file" .lean)
  verdict="$PWD/result/$tag-verdict.json"
  log="$PWD/result/$tag-checker.log"
  python3 -I - "$PWD/canonical/tools/check.sh" "$file" "$verdict" "$PWD/formal" > "result/$tag-command.json" <<'PY'
import json
import sys
print(json.dumps({"arguments": ["bash", *sys.argv[1:4]], "OMA_FC": sys.argv[4],
                  "working_directory": str(__import__("pathlib").Path(sys.argv[1]).parent.parent),
                  "platform": "native Darwin aarch64", "inner_checker": "canonical tools/check.sh"}, indent=2))
PY
  rc=0
  (
    cd canonical
    OMA_FC="$PWD/../formal" timeout -k 20 6800 bash tools/check.sh "$file" "$verdict"
  ) >"$log" 2>&1 || rc=$?
  cat "$log"
  printf '%s\n' "$rc" > "result/$tag-checker.exit"
  if test -f "$verdict"; then cat "$verdict"; fi
  if test "$rc" != 0; then exit "$rc"; fi
  python3 -I - "$verdict" "$file" <<'PY'
import json
import sys
from pathlib import Path
receipt = json.loads(Path(sys.argv[1]).read_bytes())
if receipt.get("file") != sys.argv[2] or receipt.get("verdict") != "accepted":
    raise SystemExit("The canonical checker did not accept the assigned file.")
PY
done < result/selection.txt

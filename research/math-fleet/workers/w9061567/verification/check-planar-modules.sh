#!/usr/bin/env bash
# Check the original seven sharpness modules using the same Mathlib checkout as the stock proof.
set -euo pipefail
worker=$(git rev-parse --show-toplevel)
w=research/math-fleet/workers/w9061567
stock="$worker/verification-result"
source_commit=$(git -C "$worker" rev-parse HEAD)
root=${1:?Pass the stock build directory}
formal="$root/formal"
export PATH="$root/lean-4.33.1-linux/bin:$PATH"
test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$formal/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(cat "$formal/lean-toolchain")" = leanprover/lean4:v4.33.1
out="$stock/planar-modules"
mkdir -p "$out"
temp=$(mktemp -d)
cd "$formal"
base_path=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$temp:$(python3 -c 'import os,sys;print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep)))' "$base_path")"
lean --version | tee "$out/lean-version.txt"
cd "$temp"
: > "$out/sources.tsv"
for p in independent/SharpSpanCertificates lemmas/FiniteChains lemmas/Reflection independent/SharpSpanFixtures independent/PlanarSharpness independent/CanonicalSharpness independent/CanonicalPlanarSharpness; do
  name=${p##*/}
  file="$w/$p.lean"
  git -C "$worker" show "$source_commit:$file" > "$name.lean"
  blob=$(git hash-object "$name.lean")
  digest=$(sha256sum "$name.lean" | cut -d ' ' -f1)
  printf '%s\t%s\t%s\n' "$file" "$blob" "$digest" >> "$out/sources.tsv"
  echo "Compiling $name"
  nice -n 10 lean -j 2 --json -DwarningAsError=true -o "$name.olean" "$name.lean" > "$out/$name.jsonl" 2>&1 || { cat "$out/$name.jsonl"; exit 1; }
done
cat > Audit.lean <<'LEAN'
import CanonicalPlanarSharpness
#print axioms H3CanonicalPlanar.all_fifteen_necessary
LEAN
cp Audit.lean "$out/Audit.lean"
nice -n 10 lean -j 2 --json -DwarningAsError=true Audit.lean | tee "$out/axioms.jsonl"
python3 - "$out" "$source_commit" <<'PY'
import json
from pathlib import Path
import re
import sys
out = Path(sys.argv[1])
rows = [json.loads(line) for path in sorted(out.glob("*.jsonl")) for line in path.read_text().splitlines() if line.strip()]
assert not any(row.get("severity") in ("error", "warning") for row in rows), rows
pattern = r"'H3CanonicalPlanar\.all_fifteen_necessary' depends on axioms: \[([^\]]*)\]"
reports = [m for row in rows if row.get("severity") == "information" and (m := re.fullmatch(pattern, row.get("data","").strip()))]
assert len(reports) == 1, rows
axioms = sorted(a.strip() for a in reports[0].group(1).split(","))
assert axioms == ["Classical.choice", "Quot.sound", "propext"], axioms
receipt = {"theorem": "H3CanonicalPlanar.all_fifteen_necessary", "input_commit": sys.argv[2], "modules_compiled": 7, "axioms": axioms, "warnings": 0, "errors": 0, "exit_status": 0}
(out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
PY

#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
receipt="$root/result/h4-segmented"
mkdir -p "$receipt"
git -C "$root/harness" show HEAD:research/math-fleet/workers/w9061608/path-reduction/repair-h4/Candidate.lean > "$receipt/Candidate.lean"
git -C "$root/harness" show HEAD:cleanup/e64-h4-segmented/BlockSupport.lean > "$receipt/BlockSupport.lean"
printf '%s  %s\n' 5012c89105e5a68726981349496645ba3187a335b6cc4fe43dac8c4b1fe049b8 "$receipt/Candidate.lean" | sha256sum -c
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
git -C "$root/harness" show HEAD:cleanup/e64-h4-segmented/Plan14.leanpart > "$receipt/Plan14.leanpart"
git -C "$root/harness" show HEAD:cleanup/e64-h4-segmented/Case14.leanpart > "$receipt/Case14.leanpart"
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import re,sys
r=Path(sys.argv[1]);raw=(r/'Candidate.lean').read_bytes()
assert sha256(raw).hexdigest()=='5012c89105e5a68726981349496645ba3187a335b6cc4fe43dac8c4b1fe049b8'
s=raw.decode('utf-8');prefix=s[:s.index('namespace W402.LongestPath.Fixed.P13\n')]
a=s.index('namespace W402.LongestPath.Fixed.P14\n');e=s.index('end W402.LongestPath.Fixed.P14',a)+len('end W402.LongestPath.Fixed.P14')
block,k=re.subn(r'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : \(packet\.visit 14\)\.isSome = true := by\n  decide \+kernel\n\n','',s[a:e]);assert k==1
support=(r/'BlockSupport.lean').read_bytes();assert sha256(support).hexdigest()=='f6bc8bdd9e2617adbb78703e2b1a56b931a6bd11e03034e455cade5b4d57c6b2'
plan=(r/'Plan14.leanpart').read_bytes();assert sha256(plan).hexdigest()=='73cc7f3c07031fc3de77afc8168322e890b67143ca8fdf1695b8b2a5668a96bc'
ns='W402.LongestPath.Fixed.BlockPlanData';end='end '+ns
support=support.decode().replace(end,plan.decode()+'\n'+end,1)
body=(r/'Case14.leanpart').read_bytes().decode()
result=(prefix+block+'\n\n'+support+'\n'+body).encode('utf-8')
assert sha256(result).hexdigest()=='3b739252cb5adc67a72e4dfe6e85aa1e1e9fdf765033fd62c5463fac6c1e428b',sha256(result).hexdigest()
(r/'BlockP14.lean').write_bytes(result)
PY
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
# Exact module name from the candidate's immutable import.
module=$(head -1 "$receipt/Candidate.lean" | cut -d' ' -f2)
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1 || { tail -100 "$receipt/build-r2.log"; exit 2; }
run_case() {
  local name="$1" limit="$2" audits="$3" rc=0
  cp "$receipt/$name.lean" "$formal/$name.lean"
  sha256sum -b "$receipt/$name.lean" > "$receipt/$name.sha256"
  printf '%s\n' "timeout $limit lake env lean -j1 -DElab.async=false -DwarningAsError=true $name.lean" | tee "$receipt/$name.command.txt"
  start=$(date +%s)
  timeout "$limit" lake env lean -j1 -DElab.async=false -DwarningAsError=true "$name.lean" > "$receipt/$name.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "$receipt/$name.exit.txt"
  printf '%s\n' "$(( $(date +%s) - start ))" > "$receipt/$name.seconds.txt"
  cat "$receipt/$name.log"
  if [ "$rc" -eq 0 ]; then
    python3 -I - "$receipt/$name.log" "$audits" <<'PY' || rc=2
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text(encoding="utf-8")
reports=re.findall(r"depends on axioms:\s*\[([^]]*)\]",s)
empty=re.findall(r"does not depend on any axioms",s)
assert len(reports)+len(empty)==int(sys.argv[2]), (reports,empty)
for report in reports:
    assert set(x.strip() for x in report.split(",") if x.strip()) <= {"propext","Classical.choice","Quot.sound"},report
PY
  fi
  printf '%s\n' "$rc" > "$receipt/$name.audit-exit.txt"
  return "$rc"
}
run_case BlockP14 1800 4

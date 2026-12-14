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
git -C "$root/harness" show HEAD:cleanup/e64-h4-segmented/Order16.zip > "$receipt/Order16.zip"
printf '%s  %s\n' 40e346d2d18fd713e0d496a0c8d7fbf8df91532ce0dc663bb6d59c82d1d8c143 "$receipt/Order16.zip" | sha256sum -c
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import zipfile,sys
r=Path(sys.argv[1])
with zipfile.ZipFile(r/'Order16.zip') as z:
    assert set(z.namelist())=={'Plan16.leanpart','Case16.leanpart'}
    for name,expected in [('Plan16.leanpart','f58164cf22fed70117c4c5c4e84e5c33d3672ba0e9d238ffcae909663b6adbc1'),('Case16.leanpart','16e918fb60afc8c1c817ba5aa9aba2f11b45cc6337203a82aae7340c805d70f4')]:
        data=z.read(name)
        assert sha256(data).hexdigest()==expected
        (r/name).write_bytes(data)
PY
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import re,sys
r=Path(sys.argv[1]);raw=(r/'Candidate.lean').read_bytes()
assert sha256(raw).hexdigest()=='5012c89105e5a68726981349496645ba3187a335b6cc4fe43dac8c4b1fe049b8'
s=raw.decode('utf-8');prefix=s[:s.index('namespace W402.LongestPath.Fixed.P13\n')]
a=s.index('namespace W402.LongestPath.Fixed.P16\n');e=s.index('end W402.LongestPath.Fixed.P16',a)+len('end W402.LongestPath.Fixed.P16')
block,k=re.subn(r'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : \(packet\.visit 16\)\.isSome = true := by\n  decide \+kernel\n\n','',s[a:e]);assert k==1
support=(r/'BlockSupport.lean').read_bytes();assert sha256(support).hexdigest()=='f6bc8bdd9e2617adbb78703e2b1a56b931a6bd11e03034e455cade5b4d57c6b2'
plan=(r/'Plan16.leanpart').read_bytes();assert sha256(plan).hexdigest()=='f58164cf22fed70117c4c5c4e84e5c33d3672ba0e9d238ffcae909663b6adbc1'
ns='W402.LongestPath.Fixed.BlockPlanData';end='end '+ns
support=support.decode().replace(end,plan.decode()+'\n'+end,1)
body=(r/'Case16.leanpart').read_bytes().decode()
result=(prefix+block+'\n\n'+support+'\n'+body).encode('utf-8')
assert sha256(result).hexdigest()=='236d1ca4315e3f69f278f0b9a71eae47fe9c2a43875d3eb08e91dd02adc260e4',sha256(result).hexdigest()
(r/'BlockP16.lean').write_bytes(result)
PY
git -C "$root/harness" show HEAD:cleanup/e64-h4-segmented/Hinted16Patch.zip > "$receipt/Hinted16Patch.zip"
printf '%s  %s\n' 97c68f2c83fc77e89eefac00c9a9ab2b64b81f1979ca8bff6502cbe3193de232 "$receipt/Hinted16Patch.zip" | sha256sum -c
python3 -I - "$receipt" <<'PY'
from pathlib import Path
import sys, zipfile
r=Path(sys.argv[1]); p=r/'Hinted16Patch'; p.mkdir(exist_ok=True)
with zipfile.ZipFile(r/'Hinted16Patch.zip') as z:
    assert set(z.namelist())=={'HintBridge.leanpart','Hint16.leanpart','materialize.py'}
    for name in z.namelist():
        (p/name).write_bytes(z.read(name))
PY
python3 -I "$receipt/Hinted16Patch/materialize.py" "$receipt"
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
root=Path(sys.argv[1])
old_new=[('      (by rw [b.diagram.cachedNeighbors_eq]))','      (by\n        rw [b.diagram.cachedNeighbors_eq]\n        rfl))'),('    PackedBoard.hintedSurvivors_eq, Diagram.hintedExpansion, BoardEdit.choices_diagram]','    PackedBoard.hintedSurvivors_eq, Diagram.hintedExpansion]\n  exact BoardEdit.choices_diagram b.diagram u.val (b.diagram.markTest u)\n    (decide (b.diagram.size < 21 ∧ b.diagram.exposed order u.val (fronts u.val) = false))\n    (fun j => (b.diagram.hintedSurvivors order u (fun j => b.diagram.exposed order j (fronts j)) hint).testBit j)')]
for name,old_hash,new_hash in [('HintBridgeDiagnostic.lean','17ab301206893983c695cdc6da2c7767c7ef673a3fb4a29a5eeab429ea04349c','f8274c85633b7e2d8bd0fa9551f5cc5dd9421dc7b40bb16d00060e8c5d8c37c7'),('HintedP16.lean','54b0675b4b14465a86feeb98a73d74ca68c9fb31060e92eaf7a88e9bec544f68','63666b65a1e9d1e589955e5cf58d234ce0e3c00250ff25ef97c068f191f6e2f3')]:
    p=root/name; raw=p.read_bytes(); assert sha256(raw).hexdigest()==old_hash
    s=raw.decode('utf-8')
    for a,b in old_new:
        assert s.count(a)==1,(name,a,s.count(a));s=s.replace(a,b)
    raw=s.encode('utf-8'); assert sha256(raw).hexdigest()==new_hash
    p.write_bytes(raw);print(name,sha256(raw).hexdigest(),len(raw))
PY
git -C "$root/harness" show HEAD:cleanup/e64-h4-segmented/Direct16Patch.gz > "$receipt/Direct16Patch.gz"
python3 -I "$root/harness/cleanup/e64-h4-segmented/materialize_direct.py" "$receipt"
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
python3 -I "$root/harness/cleanup/e64-h4-segmented/materialize_fan_bridge.py" "$receipt" "$root/harness/cleanup/e64-h4-segmented"

# Previously accepted fan bridge is not recompiled. Check exact prospective H2.
python3 -I "$root/harness/cleanup/e64-h4-segmented/stage_split.py" "$root" | tee "$receipt/split-source-pins.txt"
item="proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.H2.lean"
python3 -I "$root/harness/cleanup/e64-h4-segmented/materialize_single16.py" "$receipt" "$root/harness/cleanup/e64-h4-segmented" "$canonical/$item" | tee "$receipt/single16-source-pin.txt"
python3 -I "$root/harness/cleanup/e64-h4-segmented/optimize_direct16.py" "$canonical/$item" | tee "$receipt/single16-optimized-source-pin.txt"
mkdir -p "$receipt/proofs"
cp "$canonical/$item" "$receipt/$item"
cd "$canonical"
git add --sparse -- reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.lean reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R2.H4.R1.lean "$item"
git -c user.name="Math Fleet" -c user.email=math-fleet@users.noreply.github.com commit -m "Stage exact prospective order-16 fan proof and prerequisites for verification only"
git rev-parse HEAD > "$receipt/single16-staged-commit.txt"
git rev-parse HEAD^{tree} > "$receipt/single16-staged-tree.txt"
printf '%s\n' 3a8dd931a0a69d24259f169da4a17439b0322a72 > "$receipt/canonical-base.txt"
python3 -I tools/lint.py "$item" data/catalog.json > "$receipt/single16.lint.json"

# Diagnostic only: the full stock candidate already timed out.
group="$DIAG_GROUP"
[[ "$group" =~ ^[0-3]$ ]]
source="$receipt/$item"
printf '%s  %s\n' 28f023ff67e48ca9aa1d402ddc11c872bbd355b530e975cabc30997ad23084e8 "$source" | sha256sum -c
module=$(head -1 "$source" | cut -d' ' -f2)
cd "$formal"
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-h4-diagnostic.log" 2>&1
lake build "$module" > "$receipt/build-h4-diagnostic.log" 2>&1
python3 -I - "$source" "$receipt" "$group" <<'PY'
from pathlib import Path
import sys, hashlib, json
raw=Path(sys.argv[1]).read_bytes(); r=Path(sys.argv[2]); group=int(sys.argv[3])
assert hashlib.sha256(raw).hexdigest()=='28f023ff67e48ca9aa1d402ddc11c872bbd355b530e975cabc30997ad23084e8'
s=raw.decode('utf-8')
marker='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\nprivate theorem local16Chunk0'
assert s.count(marker)==1
ns='W402.LongestPath.Fixed.BlockPlanData'
prefix=s.split(marker)[0]
doc='/- Finite graph certificates for the bounded two-defect dyadic cycle theorem. -/'
assert prefix.count(doc)==1
prefix=prefix.replace(doc,'/-! Finite graph certificates for the bounded two-defect dyadic cycle theorem. -/',1)
base=prefix+'''set_option maxRecDepth 100000 in
/-- Check one original order-16 local certificate task, for native profiling only. -/
def diagnosticLocal16 (i : Nat) : Bool :=
  localCheck (programHinted 16 8 hint16 P16.packet.destination (P16.packet.read 16)) (p16.board 16) (p16.task i)

end W402.LongestPath.Fixed.BlockPlanData

#print axioms W402.LongestPath.Fixed.BlockPlanData.diagnosticLocal16
'''
(r/'Order16DiagnosticBase.lean').write_bytes(base.encode())
# Balanced using independently replayed certificate instruction counts, not Lean timings.
groups=[[18,6,12,24,7,8,17,28],[19,10,11,13,14,15],[0,20,21,9,5,25,27,16],[1,2,22,3,23,4,26]]
assert sorted(i for ids in groups for i in ids)==list(range(29))
ids=groups[group]
for i in ids:
    name=f'Order16Task{i}'
    src=f'''import Order16DiagnosticBase

/-! Isolated kernel check of order-16 certificate task {i}. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The original local certificate check at task {i} succeeds. -/
theorem {name} : {ns}.diagnosticLocal16 {i} = true := by
  decide +kernel

#print axioms {name}
'''
    (r/(name+'.lean')).write_bytes(src.encode())
(r/'diagnostic-plan.json').write_text(json.dumps({'group':group,'ids':ids,'replayed_nodes':[1285,1286,1286,1296][group],'base_sha256':hashlib.sha256(base.encode()).hexdigest(),'candidate_sha256':hashlib.sha256(raw).hexdigest(),'scope':'isolated native local obligations, not stock acceptance'},indent=2)+'\n')
PY
cp "$receipt/Order16DiagnosticBase.lean" "$formal/Order16DiagnosticBase.lean"
mkdir -p "$formal/.lake/build/lib/lean"
base_rc=0
printf '%s\n' 'timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true -o .lake/build/lib/lean/Order16DiagnosticBase.olean Order16DiagnosticBase.lean' > "$receipt/diagnostic-base.command.txt"
base_start=$(date +%s)
timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true -o .lake/build/lib/lean/Order16DiagnosticBase.olean Order16DiagnosticBase.lean > "$receipt/diagnostic-base.log" 2>&1 || base_rc=$?
printf '%s\n' "$base_rc" > "$receipt/diagnostic-base.exit.txt"
printf '%s\n' "$(( $(date +%s) - base_start ))" > "$receipt/diagnostic-base.seconds.txt"
if [ "$base_rc" -ne 0 ]; then cat "$receipt/diagnostic-base.log"; exit "$base_rc"; fi
sha256sum -b "$formal/.lake/build/lib/lean/Order16DiagnosticBase.olean" > "$receipt/diagnostic-base.olean.sha256"
overall=0
for f in "$receipt"/Order16Task*.lean; do
  name=$(basename "$f" .lean)
  cp "$f" "$formal/$name.lean"
  sha256sum -b "$f" > "$receipt/$name.sha256"
  printf '%s\n' "timeout 240 lake env lean -j1 -DElab.async=false -DwarningAsError=true $name.lean" > "$receipt/$name.command.txt"
  start=$(date +%s); rc=0
  timeout 240 lake env lean -j1 -DElab.async=false -DwarningAsError=true "$name.lean" > "$receipt/$name.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "$receipt/$name.exit.txt"
  printf '%s\n' "$(( $(date +%s) - start ))" > "$receipt/$name.seconds.txt"
  audit=1
  if [ "$rc" -eq 0 ]; then
    audit=0
    python3 -I - "$receipt/$name.log" <<'PY' || audit=2
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text(encoding='utf-8')
reports=re.findall(r'depends on axioms:\s*\[([^]]*)\]',s)
empty=re.findall(r'does not depend on any axioms',s)
assert len(reports)+len(empty)==1,(reports,empty)
for r in reports: assert set(x.strip() for x in r.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'},r
PY
  fi
  printf '%s\n' "$audit" > "$receipt/$name.audit-exit.txt"
  echo "$name compiler=$rc axiom_audit=$audit elapsed=$(cat "$receipt/$name.seconds.txt")"
  if [ "$rc" -ne 0 ] || [ "$audit" -ne 0 ]; then overall=1; fi
done
exit "$overall"

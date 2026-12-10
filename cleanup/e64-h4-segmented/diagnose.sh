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
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import re,sys
r=Path(sys.argv[1]);raw=(r/"Candidate.lean").read_bytes()
assert sha256(raw).hexdigest()=="5012c89105e5a68726981349496645ba3187a335b6cc4fe43dac8c4b1fe049b8"
end=raw.index(b"namespace W402.LongestPath.Fixed.P14\n")
s=raw[:end].decode("utf-8")
s,k=re.subn(r"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem checked : \(packet\.visit 13\)\.isSome = true := by\n  decide \+kernel\n\n","",s)
assert k==1
s+="\n"+(r/"BlockSupport.lean").read_text(encoding="utf-8")+"\n"
names=["startCache_safe","local_sound","extendKnown_safe","runPlan_sound","Data.excludes"]
(r/"BlockPrefix.lean").write_text(s+"\n".join("#print axioms W402.LongestPath.Fixed.BlockPlanData."+n for n in names)+"\n",encoding="utf-8",newline="\n")
extra=r"""
namespace W402.LongestPath.Fixed.BlockPlanData
open W402.LongestPath
open SimpleGraph
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local13 (i : Fin 10) :
    localCheck (program 13 8 P13.packet.destination (P13.packet.read 13)) (p13.board 13) (p13.task i.val) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem schedule13 : p13.globalCheck = true := by decide +kernel

theorem root13 : p13.board 13 p13.rootId = PackedBoard.pack (pathDiagram 13) := by decide +kernel

theorem segmented_order13 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (rules : Restrictions G a b)
    (maximal : ∀ ys : List V, ys.Nodup → ys.IsChain G.Adj → ys.length ≤ 13) :
    ¬ Nonempty (((PackedBoard.pack (pathDiagram 13)).diagram).Real G.Adj (fun v => G.degree v)) :=
  p13.excludes G rules 13 P13.packet maximal local13 schedule13 root13

#print axioms local13
#print axioms schedule13
#print axioms root13
#print axioms segmented_order13
end W402.LongestPath.Fixed.BlockPlanData
"""
(r/"BlockP13.lean").write_text(s+extra,encoding="utf-8",newline="\n")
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
run_case BlockPrefix 900 5 || exit $?
run_case BlockP13 1200 4

#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
review="$root/harness/cleanup/e64-h3-cache-segments"
receipt="$root/result/sparse-prefix"
mkdir -p "$receipt"
cp "$review/../e64-h3-packed-capacity/Candidate.lean" "$receipt/OriginalCandidate.lean"
python3 -I "$review/weighted_repartition.py" "$review" "$receipt/OriginalCandidate.lean" "$receipt" 200000 | tee "$receipt/weighted-stdout.log"
python3 -I "$review/sparse_materialize.py" "$receipt/Candidate.lean" "$receipt/SparseCandidate.lean" | tee "$receipt/sparse-stdout.json"
python3 -I - "$receipt" <<'PY'
from pathlib import Path
import sys,hashlib
d=Path(sys.argv[1])
raw=(d/"SparseCandidate.lean").read_bytes()
assert hashlib.sha256(raw).hexdigest()=="de252a90021ec87bac7c3c5e96824c966f51091979cd9d70b3fee5dae76fd5a5"
marker=b"namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21"
assert raw.count(marker)==1
prefix=raw.split(marker,1)[0]+b"\n#print axioms W402.LongestPath.sparseIndices_eq\n#print axioms W402.LongestPath.PackedBoard.sparseNeighbors_eq\n#print axioms W402.LongestPath.PackedBoard.bitSurvivors_eq\n#print axioms W402.LongestPath.Fixed.LocalCertificate.ForcedWire.segmentSound\n#print axioms W402.LongestPath.Fixed.LocalCertificate.ForcedWire.skeletonSound\n"
assert hashlib.sha256(prefix).hexdigest()=="dfbcadbd699a461f2b65dcb40f8e22e7d51197b415fb1a91d254dd6b6f322193"
(d/"SparsePrefixDiagnostic.lean").write_bytes(prefix)
PY
sha256sum -b "$receipt/"*.lean | tee "$receipt/proof.sha256"
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1 || { tail -100 "$receipt/build-r2.log"; exit 2; }
cp "$receipt/SparsePrefixDiagnostic.lean" "$formal/SparsePrefixDiagnostic.lean"
printf '%s\n' 'timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true SparsePrefixDiagnostic.lean' | tee "$receipt/command.txt"
rc=0
start="$(date +%s)"
timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true SparsePrefixDiagnostic.lean > "$receipt/lean.log" 2>&1 || rc=$?
printf '%s\n' "$rc" | tee "$receipt/exit.txt"
printf '%s\n' "$(($(date +%s)-start))" | tee "$receipt/seconds.txt"
cat "$receipt/lean.log"
if [ "$rc" != 0 ]; then exit "$rc"; fi
python3 -I - "$receipt/lean.log" <<'PY'
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text(encoding="utf-8")
names=["W402.LongestPath.sparseIndices_eq","W402.LongestPath.PackedBoard.sparseNeighbors_eq","W402.LongestPath.PackedBoard.bitSurvivors_eq","W402.LongestPath.Fixed.LocalCertificate.ForcedWire.segmentSound","W402.LongestPath.Fixed.LocalCertificate.ForcedWire.skeletonSound"]
for name in names:
    m=re.search(re.escape("'"+name+"' depends on axioms: [")+r"([^\]]*)\]",s,re.S)
    if m is None:
        assert "'"+name+"' does not depend on any axioms" in s,name
    else:
        assert set(x.strip() for x in m.group(1).split(','))<= {'propext','Classical.choice','Quot.sound'},(name,m.group(1))
assert not re.search(r"warning:|error:|sorryAx",s)
PY

#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"; canonical="$root/canonical"; formal="$root/formal"
review="$root/harness/cleanup/e64-h3-cache-segments"
receipt="$root/result/direct-edge"; mkdir -p "$receipt"
cp "$review/../e64-h3-packed-capacity/Candidate.lean" "$receipt/OriginalCandidate.lean"
cp "$review/DirectEdgeCandidate.lean" "$receipt/DirectEdgeCandidate.lean"
cp "$review/DirectEdgePrefix.lean" "$receipt/DirectEdgePrefix.lean"
python3 -I "$review/direct_edge_replay.py" "$receipt/OriginalCandidate.lean" | tee "$receipt/numerical-replay.json"
(cd "$receipt"; printf '%s\n' '1d600e927ff5ee944c706271837fb8741d38ea29b2eb5544c592b1aa1f09ca9d *DirectEdgeCandidate.lean' '7c568228e2f1e5aaebe2b89151bfb87d3ce7223f449fd901a7f32a3b1536c137 *DirectEdgePrefix.lean' | sha256sum -c -)
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1
cp "$receipt/DirectEdgePrefix.lean" "$formal/DirectEdgePrefix.lean"
printf '%s\n' 'timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true DirectEdgePrefix.lean' | tee "$receipt/command.txt"
rc=0; start="$(date +%s)"
timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true DirectEdgePrefix.lean > "$receipt/lean.log" 2>&1 || rc=$?
printf '%s\n' "$rc" | tee "$receipt/exit.txt"
printf '%s\n' "$(($(date +%s)-start))" | tee "$receipt/seconds.txt"
cat "$receipt/lean.log"
if [ "$rc" != 0 ]; then exit "$rc"; fi
python3 -I - "$receipt/lean.log" <<'PY'
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text()
r=re.findall(r"depends on axioms: \[([^\]]*)\]",s,re.S)
zero=s.count("does not depend on any axioms")
assert len(r)+zero==6,(r,zero)
assert all(set(x.strip() for x in a.split(','))<= {'propext','Classical.choice','Quot.sound'} for a in r)
assert not re.search(r"warning:|error:|sorryAx",s)
PY

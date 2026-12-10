#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
review="$root/harness/cleanup/e64-h3-cache-segments"
receipt="$root/result/segments"
mkdir -p "$receipt"
cp "$review/../e64-h3-packed-capacity/Candidate.lean" "$receipt/OriginalCandidate.lean"
python3 -I "$review/segment.py" "$review/replay.py" "$receipt/OriginalCandidate.lean" "$receipt/segmentation.json" | tee "$receipt/segment-stdout.json"
python3 -I "$review/compress.py" "$receipt/segmentation.json" "$receipt/checkpoint-pages.json" | tee "$receipt/encoding-stdout.json"
python3 -I "$review/assemble.py" "$receipt/OriginalCandidate.lean" "$receipt/segmentation.json" "$receipt/checkpoint-pages.json" "$receipt/SegmentedCandidate.lean" | tee "$receipt/assembly.json"
python3 -I "$review/diagnostic.py" "$receipt" | tee "$receipt/diagnostic-sources.json"
sha256sum -b "$receipt/"*.lean | tee "$receipt/proof.sha256"
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1 || { tail -100 "$receipt/build-r2.log"; exit 2; }
overall=0
for pair in Prefix:900 First:600 Largest:1500; do
    label="$(echo "$pair" | cut -d: -f1)"
    limit="$(echo "$pair" | cut -d: -f2)"
    f="$label"Diagnostic.lean
    cp "$receipt/$f" "$formal/$f"
    printf '%s\n' "timeout $limit lake env lean -j1 -DElab.async=false -DwarningAsError=true $f" | tee "$receipt/$label-command.txt"
    rc=0; start="$(date +%s)"
    timeout "$limit" lake env lean -j1 -DElab.async=false -DwarningAsError=true "$f" > "$receipt/$label.log" 2>&1 || rc=$?
    printf '%s\n' "$rc" | tee "$receipt/$label-exit.txt"
    printf '%s\n' "$(($(date +%s)-start))" | tee "$receipt/$label-seconds.txt"
    cat "$receipt/$label.log"
    if [ "$rc" != 0 ]; then
        overall=1
        if [ "$label" = Prefix ]; then exit "$rc"; fi
    else
        python3 -I - "$receipt/$label.log" "$label" <<'PY'
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text()
r=re.findall(r"depends on axioms: \[([^\]]*)\]",s,re.S)
zero=s.count("does not depend on any axioms")
assert len(r)+zero==(5 if sys.argv[2]=='Prefix' else 1), (r,zero)
assert all(set(x.strip() for x in a.split(','))<= {'propext','Classical.choice','Quot.sound'} for a in r)
assert not re.search(r"warning:|error:|sorryAx",s)
PY
    fi
done
exit "$overall"

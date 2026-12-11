#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
review="$root/harness/cleanup/e64-h3-cache-segments"
receipt="$root/result/direct-segments"
mkdir -p "$receipt/weighted"
cp "$review/../e64-h3-packed-capacity/Candidate.lean" "$receipt/OriginalCandidate.lean"
cp "$review/DirectEdgeCandidate.lean" "$receipt/DirectEdgeCandidate.lean"
python3 -I "$review/weighted_repartition.py" "$review" "$receipt/OriginalCandidate.lean" "$receipt/weighted" 200000 | tee "$receipt/weighted-stdout.log"
python3 -I "$review/combine_direct_segments.py" "$receipt/DirectEdgeCandidate.lean" "$receipt/weighted" "$receipt" | tee "$receipt/generation-stdout.log"
(cd "$receipt"; printf '%s\n' \
 '58c712ff18fd257652a511146ba84810a8cf148da206de77fdb85e6c549541de *DirectSegmentCandidate.lean' \
 '29f6d564c0b807ba3136187d2171cf10e988cd1593e601c0d8f2872e7fccfec0 *DirectSegmentPrefix.lean' \
 'd944da16544fcdac7d6fbfa0a5ad8f18f9fa2b4c89c95d804ba2cd1527cdacd3 *FirstDirectSegment.lean' \
 '0729b9b95bcad1adafba1851b1697c67a1526d50bfa7a860f31adfb4f08e4457 *SplitWorstDirectSegment.lean' \
 '1493bf3c47d563888748fd3aabda679444554377a4ad56a57cb11bb66013f209 *GlobalWorstDirectSegment.lean' | sha256sum -c -)
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1
python3 -I "$review/materialize_packed_chords.py" "$receipt" "$review/packed-chord-fragment.txt" "$receipt/packed-chords" | tee "$receipt/packed-generation.log"
(cd "$receipt/packed-chords"; printf '%s\n' \
 '50ca9127cd29e52bd9472e5cbc044d89b7e2eed7e05b29b832bfee1db03d79ce *PackedChordSegmentCandidate.lean' \
 'f13397c3cdfa24f18df34d73946ce1d2a5abf5c3da0155da5980cd9eccd9b5e5 *PackedChordSegmentPrefix.lean' \
 'bf5483c0fd4f1f406073228c384a87daca27bb38f3c8dd6d277dd8c6f24f7a9f *FirstPackedChordSegment.lean' \
 'ed7b01cceda696ae1e521819a40c9041da138d07fc9a0e8b3ebfea552bd0c1bd *GlobalWorstPackedChordSegment.lean' | sha256sum -c -)
receipt="$receipt/packed-chords"
for pair in PackedChordSegmentPrefix:900 FirstPackedChordSegment:600; do
    label="$(echo "$pair" | cut -d: -f1)"
    limit="$(echo "$pair" | cut -d: -f2)"
    f="$label.lean"
    cp "$receipt/$f" "$formal/$f"
    printf '%s\n' "timeout $limit lake env lean -j1 -DElab.async=false -DwarningAsError=true $f" | tee "$receipt/$label-command.txt"
    rc=0; start="$(date +%s)"
    timeout "$limit" lake env lean -j1 -DElab.async=false -DwarningAsError=true "$f" > "$receipt/$label.log" 2>&1 || rc=$?
    printf '%s\n' "$rc" | tee "$receipt/$label-exit.txt"
    printf '%s\n' "$(($(date +%s)-start))" | tee "$receipt/$label-seconds.txt"
    cat "$receipt/$label.log"
    if [ "$rc" != 0 ]; then exit "$rc"; fi
    python3 -I - "$receipt/$label.log" "$label" <<'PY'
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text()
r=re.findall(r"depends on axioms: \[([^\]]*)\]",s,re.S)
zero=s.count("does not depend on any axioms")
assert len(r)+zero==(8 if sys.argv[2]=='PackedChordSegmentPrefix' else 1), (r,zero)
assert all(set(x.strip() for x in a.split(','))<= {'propext','Classical.choice','Quot.sound'} for a in r)
assert not re.search(r"warning:|error:|sorryAx",s)
PY
done

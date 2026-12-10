#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
review="$root/harness/cleanup/e64-h3-packed-capacity"
receipt="$root/result/prefix"
mkdir -p "$receipt"
cp "$review/Candidate.lean" "$receipt/Candidate.lean"
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys
d=Path(sys.argv[1]); raw=(d/'Candidate.lean').read_bytes()
assert len(raw)==357451 and sha256(raw).hexdigest()=='650ecd83f0998d553dd55e851955b0e270a394711f6bf166b02dd85669aa3ab8', ('candidate size or digest mismatch', len(raw), sha256(raw).hexdigest())
marker=b'namespace W402.LongestPath.Fixed.LocalCertificate.ForcedWire.Spanning21'
assert raw.count(marker)==1
prefix,suffix=raw.split(marker)
suffix_digest=sha256(marker+suffix).hexdigest()
assert suffix_digest=='2871c240f462aaf138d3fd293429f7c78cf7c83c09dc9d3f6bc447a78bb8c60b', ('certificate suffix SHA-256 mismatch', suffix_digest)
audit='\n'.join('#print axioms '+n for n in [
'W402.LongestPath.Fixed.LocalCertificate.Capacity.actual_in_upper',
'W402.LongestPath.Fixed.LocalCertificate.Capacity.spanning_excluded',
'W402.LongestPath.Fixed.LocalCertificate.Capacity.spanning_named_excluded',
'W402.LongestPath.Fixed.LocalCertificate.ForcedWire.packedUpperRow_eq',
'W402.LongestPath.Fixed.LocalCertificate.ForcedWire.completed',
'W402.LongestPath.Fixed.LocalCertificate.ForcedWire.three_marks_check'])
(d/'PrefixDiagnostic.lean').write_bytes(prefix+b'\n'+audit.encode()+b'\n')
PY
sha256sum -b "$receipt/Candidate.lean" "$receipt/PrefixDiagnostic.lean" | tee "$receipt/proof.sha256"
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1 || { tail -100 "$receipt/build-r2.log"; exit 2; }
cp "$receipt/PrefixDiagnostic.lean" "$formal/PrefixDiagnostic.lean"
printf '%s\n' 'timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true PrefixDiagnostic.lean' | tee "$receipt/command.txt"
rc=0
timeout 900 lake env lean -j1 -DElab.async=false -DwarningAsError=true PrefixDiagnostic.lean > "$receipt/lean.log" 2>&1 || rc=$?
printf '%s\n' "$rc" | tee "$receipt/exit-code.txt"
cat "$receipt/lean.log"
test "$rc" = 0 || exit "$rc"
python3 -I - "$receipt/lean.log" <<'PY'
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text()
r=re.findall(r"depends on axioms: \[([^\]]*)\]",s,re.S)
assert len(r)==6, r
assert all(set(x.strip() for x in a.split(','))<= {'propext','Classical.choice','Quot.sound'} for a in r)
assert not re.search(r"warning:|error:|sorryAx",s)
PY

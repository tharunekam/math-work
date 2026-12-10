#!/usr/bin/env bash
# Diagnostic only: never a stock verdict. Preserve each exact order packet.
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
receipt="$root/result/h4-diagnostic"
mkdir -p "$receipt"
source_path=research/math-fleet/workers/w9061608/path-reduction/repair-h4/Candidate.lean
git -C "$root/harness" show c8d7210031252cee79d27d229d74d42429bf0e27:"$source_path" > "$receipt/Candidate.lean"
printf '%s  %s\n' 5f4953319d1dc23c0cb946a7735f03ae1a8c75576e7a80f194cd9225adfc517e "$receipt/Candidate.lean" | sha256sum -c
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
python3 -I - "$receipt" <<'PY'
from pathlib import Path
from hashlib import sha256
import sys, re, json
r = Path(sys.argv[1])
raw = (r / "Candidate.lean").read_bytes()
assert len(raw) == 385403
assert sha256(raw).hexdigest() == "5f4953319d1dc23c0cb946a7735f03ae1a8c75576e7a80f194cd9225adfc517e"
matches = list(re.finditer(rb"(?m)^namespace W402\.LongestPath\.Fixed\.P(1[3-9]|20)\r?$", raw))
assert [int(m.group(1)) for m in matches] == list(range(13,21))
end = re.search(rb"(?m)^namespace W9061608\.PathCases\r?$", raw)
assert end and end.start() > matches[-1].start()
prefix = raw[:matches[0].start()]
names = ["W402.ByteDegree.byteWeight_eq",
         "W402.LongestPath.PackedBoard.setNeighbors_eq",
         "W402.LongestPath.PackedBoard.weight_eq",
         "W402.LongestPath.PackedBoard.quickMark_eq",
         "W402.LongestPath.PackedBoard.quickReject_eq",
         "W402.LongestPath.Fixed.not_real_of_visit",
         "W402.LongestPath.Fixed.Packet.exists_of_visit"]
def audits(ns):
    return ("\n" + "\n".join("#print axioms "+n for n in ns) + "\n").encode()
(r / "PrefixDiagnostic.lean").write_bytes(prefix + audits(names))
rows = []
for i,m in enumerate(matches):
    n = int(m.group(1))
    stop = matches[i+1].start() if i+1<len(matches) else end.start()
    packet = raw[m.start():stop]
    assert re.search(rb"theorem checked : \(packet\.visit "+str(n).encode()+rb"\)\.isSome = true",packet)
    (r / f"P{n}Diagnostic.lean").write_bytes(prefix + packet + audits([f"W402.LongestPath.Fixed.P{n}.checked"]))
    rows.append({"order":n,"packet_sha256":sha256(packet).hexdigest(),"packet_bytes":len(packet)})
(r/"split.json").write_text(json.dumps({"prefix_bytes":len(prefix),"prefix_sha256":sha256(prefix).hexdigest(),"orders":rows},indent=2)+"\n",encoding="utf-8")
PY
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1 || { tail -100 "$receipt/build-r2.log"; exit 2; }
run_case() {
  local name="$1" limit="$2" audits="$3" rc=0
  cp "$receipt/$name.lean" "$formal/$name.lean"
  sha256sum -b "$receipt/$name.lean" > "$receipt/$name.sha256"
  printf '%s\n' "timeout $limit lake env lean -j1 -DElab.async=false $name.lean" | tee "$receipt/$name.command.txt"
  start=$(date +%s)
  timeout "$limit" lake env lean -j1 -DElab.async=false "$name.lean" > "$receipt/$name.log" 2>&1 || rc=$?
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
run_case PrefixDiagnostic 900 7 || exit $?
failed=0
# Check endpoints first to distinguish certificate scaling from common-prefix errors.
for n in 13 20 14 15 16 17 18 19; do
  run_case "P${n}Diagnostic" 480 1 || failed=1
done
exit "$failed"

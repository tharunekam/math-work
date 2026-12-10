#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$GRAPH_LEAN_BIN"):$PATH" LC_ALL=C.UTF-8 PYTHONUTF8=1
root="$PWD"
canonical="$root/canonical"
formal="$root/formal"
review="$root/harness/cleanup/e64-h3-prefix-transport"
receipt="$root/result/prefix"
mkdir -p "$receipt"
python3 -I "$review/reproduce.py" | tee "$receipt/reproduce.log"
cp "$review/reproduce.py" "$receipt/reproduce.py"
cp "$review/previous-diagnostic.log" "$receipt/previous-diagnostic.log"
cp "$review/Candidate.lean" "$receipt/Candidate.lean"
sha256sum -b "$receipt/Candidate.lean" > "$receipt/candidate.sha256"
cp "$review/PrefixDiagnostic.lean" "$receipt/PrefixDiagnostic.lean"
sha256sum -b "$receipt/PrefixDiagnostic.lean" | tee "$receipt/proof.sha256"
git -C "$root/harness" rev-parse HEAD > "$receipt/harness-commit.txt"
git -C "$canonical" rev-parse HEAD > "$receipt/staged-canonical-commit.txt"
git -C "$formal" rev-parse HEAD > "$receipt/formal-commit.txt"
lean --version | tee "$receipt/lean-version.txt"
cd "$formal"
module=OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R2
lean --run "$canonical/tools/oma_stage.lean" "$canonical" "$module" > "$receipt/stage-r2.log" 2>&1
lake build "$module" > "$receipt/build-r2.log" 2>&1 || { tail -100 "$receipt/build-r2.log"; exit 2; }
cp "$receipt/PrefixDiagnostic.lean" "$formal/PrefixDiagnostic.lean"
printf '%s\n' 'timeout 900 lake env lean -j1 -DElab.async=false PrefixDiagnostic.lean' | tee "$receipt/command.txt"
rc=0
timeout 900 lake env lean -j1 -DElab.async=false PrefixDiagnostic.lean > "$receipt/lean.log" 2>&1 || rc=$?
printf '%s\n' "$rc" | tee "$receipt/exit-code.txt"
cat "$receipt/lean.log"
if [ "$rc" -eq 0 ]; then
  python3 -I - "$receipt/lean.log" <<'PY'
import re, sys
from pathlib import Path
log = Path(sys.argv[1]).read_text(encoding="utf-8")
reports = re.findall(r"depends on axioms:\s*\[([^]]*)\]", log)
assert len(reports) == 5, reports
for report in reports:
    assert set(x.strip() for x in report.split(",")) <= {"propext", "Classical.choice", "Quot.sound"}, report
print("Five supporting declarations have only standard axioms.")
PY
fi
exit "$rc"

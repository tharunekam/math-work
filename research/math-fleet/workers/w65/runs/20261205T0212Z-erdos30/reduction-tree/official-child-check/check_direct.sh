#!/usr/bin/env bash
set -euo pipefail
export PATH="$RUNNER_TEMP/lean-4.33.1-linux/bin:$PATH"
work="$GITHUB_WORKSPACE"
out="$work/results"
target='proofs/Erdos30.erdos_30.R3.H1.R1.H1.lean'
parent='Erdos30.erdos_30.R3'
child='Erdos30.erdos_30.R3.H1.R1'
parent_mod='OMAReductions/R_Erdos30_erdos_30_R3'
child_mod='OMAReductions/R_Erdos30_erdos_30_R3_H1_R1'
test "$(git -C "$work/oma" rev-parse HEAD)" = "$OMA"
printf 'upstream-oma=%s\n' "$OMA" >> "$out/revisions.txt"
cd "$work/oma"
for rel in "reductions/$parent.lean" "reductions/$child.lean" tools/lint.py; do
  printf '%s  %s\n' "$(git hash-object "$rel")" "$rel"
done > "$out/source-checks.txt"
test "$(git hash-object "reductions/$parent.lean")" = 527027c56b65e8a934c968e9a5db5846ef609e62
test "$(git hash-object "reductions/$child.lean")" = 2d7f393e641b44735b8258a93aaa66902ffc1d67
test "$(git hash-object tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
test ! -e tools/step-disproofs-enabled
mkdir -p proofs
cp "$work/$SOURCE_DIR/reduction-tree/official-child-check/$target" "$target"
sha256sum "$target" > "$out/proof.sha256"
python3 tools/lint.py "$target" data/catalog.json > "$out/lint.json" || true
python3 - "$out/lint.json" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
assert r["ok"] is False and r["polarity"] == "disproof"
assert r["target"] == "OMA.R_Erdos30_erdos_30_R3_H1_R1.H1"
assert r["errors"] == ["step disproof submissions are not enabled yet; file a false-step review report"]
PY
cd "$work/formal"
mkdir -p OMAReductions .lake/build/lib/lean/OMAReductions
cp "$work/oma/reductions/$parent.lean" "$parent_mod.lean"
cp "$work/oma/reductions/$child.lean" "$child_mod.lean"
cp "$work/oma/$target" Evidence.lean
cat > EvidenceAudit.lean <<'EOF'
import Evidence
/-! Type and axiom audit for the exact-doubling reduction hypothesis. -/
example : ¬ (OMA.R_Erdos30_erdos_30_R3_H1_R1.H1) := OMA.disproof
#print axioms OMA.disproof
EOF
cp EvidenceAudit.lean "$out/EvidenceAudit.lean"
check_module() {
  local name=$1
  shift
  printf '%s\n' "lake env lean --json -DautoImplicit=false $*" > "$out/$name.command"
  local rc=0
  lake env lean --json -DautoImplicit=false "$@" > "$out/$name.jsonl" 2> "$out/$name.stderr" || rc=$?
  printf '%s\n' "$rc" > "$out/$name.exit"
  cat "$out/$name.jsonl" "$out/$name.stderr"
  return "$rc"
}
check_module R3 -o ".lake/build/lib/lean/$parent_mod.olean" "$parent_mod.lean"
check_module R3Child -o ".lake/build/lib/lean/$child_mod.olean" "$child_mod.lean"
check_module Evidence -o .lake/build/lib/lean/Evidence.olean Evidence.lean
check_module EvidenceAudit EvidenceAudit.lean
python3 - "$out" <<'PY'
import json, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
for name in ("R3", "R3Child", "Evidence", "EvidenceAudit"):
    logs = [json.loads(s) for s in (root/f"{name}.jsonl").read_text().splitlines() if s.strip()]
    assert (root/f"{name}.exit").read_text().strip() == "0"
    assert not (root/f"{name}.stderr").read_text().strip()
    if name in {"Evidence", "EvidenceAudit"}:
        assert all(x["severity"] == "information" for x in logs), (name, logs)
    if name == "EvidenceAudit":
        assert len(logs) == 1
        m = re.fullmatch(r"'OMA\.disproof' depends on axioms: \[([^\]]*)\]", logs[0]["data"].strip())
        assert m and set(map(str.strip, m[1].split(","))) == {"propext", "Classical.choice", "Quot.sound"}
PY

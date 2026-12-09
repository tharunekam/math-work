#!/usr/bin/env bash
set -euo pipefail

# Run from the root that contains candidate, official, and formal.
root=$PWD
result=$root/result
mkdir -p "$result"
lemmas=lemmas/numeric-primes-58f9
target="proofs/${PARENT}.H3.lean"
git -C candidate rev-parse HEAD > "$result/research-commit.txt"
git -C official rev-parse HEAD > "$result/upstream-commit.txt"
test "$(cat "$result/upstream-commit.txt")" = "$PIN"
test -z "$(git -C official ls-tree HEAD -- "$target")"
src="$root/candidate/$lemmas/Registered.lean"
test "$(git hash-object "$src")" = 9e292f19a977978d8dc4a9fc75222d7b44f4ad1a
printf '%s  %s\n' 8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399 "$src" > "$result/sha256.txt"
sha256sum -c "$result/sha256.txt"

cd formal
cp "$root/candidate/$lemmas/PrimeCases.lean" PrimeCases.lean
lake env lean -j1 -o PrimeCases.olean PrimeCases.lean > "$result/prime-cases-compile.log" 2>&1
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" leanchecker -v PrimeCases > "$result/prime-cases-kernel.log" 2>&1
cat > AuditPrimeCases.lean <<'LEAN'
import PrimeCases

/-! Axiom audit of the two primality case splits. -/
#print axioms Erdos1052.NumericPrimeCases.seven
#print axioms Erdos1052.NumericPrimeCases.tagBounds
LEAN
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" lean AuditPrimeCases.lean > "$result/prime-cases-axioms.log" 2>&1
cat "$result/prime-cases-axioms.log"

cd "$root/official"
mkdir -p proofs
cp "$src" "$target"
git add --sparse -- "$target"
git -c user.name='Proof checker' -c user.email='checker@localhost' commit -qm '[problem-Erdos1052.erdos_1052][sess-20261209-0347-58f9] checkpoint: clean numeric H3 replay | remaining sorrys: 0 (candidate)'
git rev-parse HEAD > "$result/checked-commit.txt"
git diff --name-status HEAD^ HEAD > "$result/diff.txt"
test "$(cat "$result/diff.txt")" = "$(printf 'A\t%s' "$target")"
python3 -I tools/proof_checkout.py "$target"
python3 -I tools/lint.py "$target" data/catalog.json > "$result/lint.json"
export OMA_FC="$root/formal" OMA_CHECK_GIT_SOURCE=1
printf 'OMA_FC=%q OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh %q %q\n' "$OMA_FC" "$target" "$result/verdict.json" > "$result/command.txt"
rc=0
bash tools/check.sh "$target" "$result/verdict.json" > "$result/checker.stdout" 2> "$result/checker.stderr" || rc=$?
printf '%d\n' "$rc" > "$result/exit-code.txt"
cat "$result/checker.stdout" "$result/checker.stderr"
test "$rc" = 0
python3 -I - "$result/verdict.json" "$target" <<'PY'
import json, re, sys
v = json.load(open(sys.argv[1]))
assert v["ok"] is True and v["verdict"] == "accepted" and v["errors"] == [], v
assert v["file"] == sys.argv[2] and v["theorem"] == "OMA.solution", v
assert v["target"] == "OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H3", v
audit = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", v["log"])
assert len(audit) >= 2, v
report = " ".join(audit[-1].split())
if report != "'OMA.solution' does not depend on any axioms":
    m = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", report)
    assert m and set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, report
PY

#!/usr/bin/env bash
set -euo pipefail

# Run from the root that contains candidate, official, and formal.
root=$PWD
result=$root/result
mkdir -p "$result"
lemmas=lemmas/numeric-primes-58f9
target="proofs/${PARENT}.H3.lean"
mode=${1:-full}
case "$mode" in prepare|check|full) ;; *) echo "Expected prepare, check or full" >&2; exit 64 ;; esac
helpers="$root/candidate/verification/erdos1052/witeg-forest/numeric-primes-58f9"
if [[ "$mode" != check ]]; then
git -C candidate rev-parse HEAD > "$result/research-commit.txt"
git -C official rev-parse HEAD > "$result/upstream-commit.txt"
test "$(cat "$result/upstream-commit.txt")" = "$PIN"
test -z "$(git -C official ls-tree HEAD -- "$target")"
src="$root/candidate/$lemmas/Registered.lean"
test "$(git hash-object "$src")" = 9e292f19a977978d8dc4a9fc75222d7b44f4ad1a
printf '%s  %s\n' 8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399 "$src" > "$result/sha256.txt"
sha256sum -c "$result/sha256.txt"

printf '%s  %s\n' 95dbd2e036f3d7138917cdccda5b55e67d4cd44eb6dcc065d9ea8241a645676f "$root/candidate/$lemmas/PrimeCases.lean" | sha256sum -c -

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
git -c user.name='Proof checker' -c user.email='checker@localhost' commit -qm '[problem-Erdos1052.erdos_1052][sess-20261209-2323-e6b4] checkpoint: clean numeric H3 replay | remaining sorrys: 0 (candidate)'
git rev-parse HEAD > "$result/checked-commit.txt"
git diff --name-status HEAD^ HEAD > "$result/diff.txt"
test "$(cat "$result/diff.txt")" = "$(printf 'A\t%s' "$target")"
python3 -I tools/proof_checkout.py "$target"
python3 -I tools/lint.py "$target" data/catalog.json > "$result/lint.json"

# Recover exact dependency setup before the unchanged official proof gate.
echo 'H3_RECOVERY phase=bind-and-stage'
python3 -I - "$root" "$result" <<'PYRECOVERY'
from pathlib import Path
import hashlib, json, subprocess, sys
root, result = map(Path, sys.argv[1:])
pins = json.loads("{\"official_base\":\"679604ac18d66967a381c1e89c5b0d2c67712bf9\",\"reference_checked_commit\":\"315678bc25db214915abf4dfe85d5440c4ffdcd9\",\"expected_checked_tree\":\"846df36de296f46a9c2b66673709da23f4107d16\",\"candidate_file\":\"proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3.lean\",\"candidate_git_blob\":\"9e292f19a977978d8dc4a9fc75222d7b44f4ad1a\",\"candidate_sha256\":\"8e984a2af4d0084d948e0f84116ab1bfb4a1c58355e25a8b3e4fd8b9fa8b3399\",\"candidate_bytes\":497371,\"formal_commit\":\"9097e2f90e66d2f6244209cb1c07f7120d17ec53\",\"lean_commit\":\"819816b2e0a3bf405af45ae5c7af2491d8f5bee6\",\"lake_config_sha256\":\"94e8e9396fb97f4caddf22b62229cb1be95662aa5afec1345bd56694299e1a2c\",\"prime_cases_sha256\":\"95dbd2e036f3d7138917cdccda5b55e67d4cd44eb6dcc065d9ea8241a645676f\",\"packages\":{\"mathlib\":\"0df444a360eaa60ab8c11dca51a86af692955474\",\"plausible\":\"b7eb3304aeae834b12dda98993a37f6a41f6f0bb\",\"LeanSearchClient\":\"5f4d51b81cbd3f6b32b156bfad9056621a040404\",\"importGraph\":\"16f02aa7642864af59f1ff0e384a015994db9118\",\"proofwidgets\":\"4be2e3d5087eeb272cf5a8853b8f9dd025ef5957\",\"aesop\":\"3448c0bcc5ce01b2d1546e483ec3620e32df3d0e\",\"Qq\":\"92c15be17b7caf78c2ad767ec40f89052d908d81\",\"batteries\":\"4488d40d070b9700d4d5a6aa342f0d40c31b2a2d\",\"Cli\":\"6130a47896ce867c6a4a55373441e59e565bad0f\"},\"ancestors\":[{\"source\":\"reductions/Erdos1052.erdos_1052.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1\",\"git_blob\":\"10c01c7ff558c9e08596993653aaa0a764ad4189\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1\",\"git_blob\":\"9a775dfe13dc1cb9b6a25ce9198272af8b55f882\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1\",\"git_blob\":\"bdba04464ad637038212f8662c190f08cdf74077\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1\",\"git_blob\":\"680f66c71e57ae14821569f8d404fff379496404\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1\",\"git_blob\":\"45693c5e2406ee85567c60885f15dfabfb05308c\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1\",\"git_blob\":\"6749b7d479104e1cb4ce76997a4b44c17f0fc9e1\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2\",\"git_blob\":\"7557a36b223217b7e4f5e979d16827ab9dac20a4\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1\",\"git_blob\":\"aa7d9c0cbbeb3fe7db2bcb7aa70a9763d624a7e9\"},{\"source\":\"reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.lean\",\"module\":\"OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1\",\"git_blob\":\"462eef694d7f0a3cfb9cfe1665bcb5d54a38f66a\"}],\"checker_files\":[\"tools/check.sh\",\"tools/lint.py\",\"tools/proof_checkout.py\",\"tools/oma_stage.lean\",\"tools/oma_guard.lean\",\"tools/oma_audit.lean\",\"data/catalog.json\"],\"unchanged_stock_limits\":{\"stage_seconds\":60,\"import_build_seconds\":1200,\"candidate_seconds\":1800}}")
official, formal = root / "official", root / "formal"
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()
def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
assert git(official, "rev-parse", "HEAD^") == pins["official_base"]
assert git(official, "rev-parse", "HEAD^{tree}") == pins["expected_checked_tree"]
candidate = (official / pins["candidate_file"]).read_bytes()
assert len(candidate) == pins["candidate_bytes"]
assert blob(candidate) == pins["candidate_git_blob"]
assert hashlib.sha256(candidate).hexdigest() == pins["candidate_sha256"]
prime = root / "candidate/lemmas/numeric-primes-58f9/PrimeCases.lean"
assert hashlib.sha256(prime.read_bytes()).hexdigest() == pins["prime_cases_sha256"]
actual = {}
for path in pins["checker_files"] + [row["source"] for row in pins["ancestors"]]:
    data = (official / path).read_bytes()
    exact = subprocess.check_output(["git", "-C", str(official), "show", "HEAD:" + path])
    assert data == exact, path
    actual[path] = {"bytes": len(data), "git_blob": blob(data), "sha256": hashlib.sha256(data).hexdigest()}
for row in pins["ancestors"]:
    assert actual[row["source"]]["git_blob"] == row["git_blob"], row["source"]
assert git(formal, "rev-parse", "HEAD") == pins["formal_commit"]
for name, revision in pins["packages"].items():
    repo = formal / ".lake/packages" / name
    assert git(repo, "rev-parse", "HEAD") == revision, name
    subprocess.run(["git", "-C", str(repo), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
subprocess.run(["git", "-C", str(formal), "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)
assert pins["lean_commit"] in subprocess.check_output(["lean", "--version"], text=True)
base = subprocess.check_output(["git", "-C", str(formal), "show", "HEAD:lakefile.toml"])
config = base
for lib in ("OMAReductions", "OMAStatements"):
    config += (f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n'
               'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n').encode()
assert hashlib.sha256(config).hexdigest() == pins["lake_config_sha256"]
assert (formal / "lakefile.toml").read_bytes() in (base, config)
(formal / "lakefile.toml").write_bytes(config)
for lib in ("OMAReductions", "OMAStatements"):
    (formal / lib).mkdir(exist_ok=True)
pins["observed_checked_commit"] = git(official, "rev-parse", "HEAD")
pins["actual_source_files"] = actual
(result / "exact-source-binding.json").write_text(json.dumps(pins, indent=2) + "\n")
print("H3_RECOVERY exact input binding passed", pins["candidate_sha256"], flush=True)
PYRECOVERY
cd "$root/formal"
mod="OMAReductions.R_${PARENT//./_}"
timeout 60 lean --run "$root/official/tools/oma_stage.lean" "$root/official" "$mod" --git 2>&1 | tee "$result/ancestor-stage.log"
python3 -I - "$root/formal" "$result" <<'PYSTAGED'
from pathlib import Path
import hashlib, json, sys
formal, result = map(Path, sys.argv[1:])
pins = json.loads((result / "exact-source-binding.json").read_text())
expected = set()
for row in pins["ancestors"]:
    path = formal / (row["module"].replace(".", "/") + ".lean")
    expected.add(path.name)
    data = path.read_bytes()
    actual = pins["actual_source_files"][row["source"]]
    assert len(data) == actual["bytes"] and hashlib.sha256(data).hexdigest() == actual["sha256"], str(path)
assert {p.name for p in (formal / "OMAReductions").glob("*.lean")} == expected
print("H3_RECOVERY all nine full staged ancestors match", flush=True)
PYSTAGED
echo 'H3_RECOVERY phase=exact-ancestor-warm budget_seconds=9000'
set +e
/usr/bin/time -v -o "$result/ancestor-warm-resources.txt" timeout --signal=TERM --kill-after=30s 9000s lake build "$mod" 2>&1 | tee "$result/ancestor-warm.log"
warm_status=("${PIPESTATUS[@]}")
set -e
printf '%s\n' "${warm_status[0]}" > "$result/ancestor-warm-exit.txt"
test "${warm_status[0]}" = 0
test "${warm_status[1]}" = 0
timeout --signal=TERM --kill-after=30s 300s lake --no-build --no-cache build "$mod" 2>&1 | tee "$result/ancestor-no-build.log"
python3 -I - "$root/formal" "$result" <<'PYNATIVE'
from pathlib import Path
import hashlib, json, sys
formal, result = map(Path, sys.argv[1:])
pins = json.loads((result / "exact-source-binding.json").read_text())
records = []
for row in pins["ancestors"]:
    rel = row["module"].replace(".", "/")
    source = formal / (rel + ".lean")
    assert hashlib.sha256(source.read_bytes()).hexdigest() == pins["actual_source_files"][row["source"]]["sha256"]
    trace = formal / ".lake/build/lib/lean" / (rel + ".trace")
    assert json.loads(trace.read_text())["synthetic"] is False, str(trace)
    paths = [source]
    for facet_root in (".lake/build/lib/lean", ".lake/build/ir"):
        stem = formal / facet_root / rel
        paths.extend(p for p in stem.parent.glob(stem.name + ".*") if p.is_file())
    for path in paths:
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        records.append({"path": str(path.relative_to(formal)), "bytes": path.stat().st_size, "sha256": digest})
(result / "ancestor-native-manifest.json").write_text(json.dumps(records, indent=2) + "\n")
print("H3_RECOVERY genuine native outputs recorded; final stock verdict required", flush=True)
PYNATIVE
cd "$root"
python3 -I "$helpers/preserve.py" "$root" archive
if [[ "$mode" == prepare ]]; then exit 0; fi
fi
cd "$root/formal"
mod="OMAReductions.R_${PARENT//./_}"
timeout --signal=TERM --kill-after=30s 300s lake --no-build --no-cache build "$mod" > "$result/after-upload-no-build.log" 2>&1
tail -n 1 "$result/after-upload-no-build.log"
python3 -I "$helpers/preserve.py" "$root" rebind
python3 -I -u "$helpers/sample.py" "$root" &
sampler=$!
cleanup_sampler() {
  local saved_rc=$?
  trap - EXIT
  kill "$sampler" 2>/dev/null || :
  wait "$sampler" 2>/dev/null || :
  exit "$saved_rc"
}
trap cleanup_sampler EXIT
cd "$root/official"
echo 'H3_RECOVERY phase=unchanged-stock import_seconds=1200 candidate_seconds=1800'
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

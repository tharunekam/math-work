#!/usr/bin/env bash
# Runs on the isolated research compiler. The upstream proof checker is invoked unchanged.
set -euo pipefail
file="proofs/$TARGET.lean"
parent="${EXPECTED%.*}"
module="OMAReductions.${parent#OMA.}"
out=/out

capture() {
  local name=$1
  shift
  printf '%q ' "$@" >"$out/$name.command"
  printf '\n' >>"$out/$name.command"
  local rc=0
  "$@" >"$out/$name.stdout" 2>"$out/$name.stderr" || rc=$?
  printf '%s\n' "$rc" >"$out/$name.exit"
  return "$rc"
}

# The canonical proof path is used so the real linter sees the registered child.
cd /repo
rc=0
capture official-check bash /repo/tools/check.sh "$file" "$out/official-verdict.json" || rc=$?
test "$rc" = 1
python3 -I - <<'PY'
import json, os, pathlib
d = json.loads(pathlib.Path("/out/official-verdict.json").read_bytes())
if d["verdict"] != "rejected" or d.get("errors") != ["file larger than 512 KiB"] or d["file"] != "proofs/" + os.environ["TARGET"] + ".lean":
    raise SystemExit("Expected only the official step-size rejection, see official-verdict.json")
PY

cd "$OMA_FC"
mkdir -p OMAReductions
cat >> lakefile.toml <<'TOML'

[[lean_lib]]
name = "OMAReductions"
globs = ["OMAReductions.+"]
leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }
TOML
git diff -- lakefile.toml > "$out/library-configuration.diff"
capture stage timeout 150 lean --run /repo/tools/oma_stage.lean /repo "$module"
find OMAReductions -name '*.lean' -print0 | sort -z | xargs -0 -r sha256sum > "$out/ancestors.sha256"
test -s "$out/ancestors.sha256"
capture build-parent timeout 2400 lake build "$module"

cp "/repo/$file" W140Research.lean
cmp "/repo/$file" W140Research.lean
capture compile timeout 4800 lake env lean --json -o W140Research.olean W140Research.lean
test -s W140Research.olean
sha256sum W140Research.lean W140Research.olean > "$out/compiled.sha256"
cat > W140Audit.lean <<LEAN
import W140Research
/-! Independent type and axiom audit of the registered W140 Erdős 107 step. -/
example : _root_.$EXPECTED := _root_.OMA.solution
#print axioms _root_.OMA.solution
LEAN
cp W140Audit.lean "$out/"
# Store the verified module next to the compiled canonical ancestors. Adding
# the project source directory to LEAN_PATH would shadow the OMAReductions library.
libdir="$PWD/.lake/build/lib/lean"
ancestor_path=$(printf '%s' "$module" | tr . /)
test -f "$libdir/$ancestor_path.olean"
install -m 0644 W140Research.olean "$libdir/W140Research.olean"
cmp W140Research.olean "$libdir/W140Research.olean"
capture audit timeout 600 lake env lean --json W140Audit.lean
python3 -I - <<'PY'
import json, os, pathlib, re
root = pathlib.Path("/out")
def diagnostics(name):
    return [json.loads(line) for line in (root / (name + ".stdout")).read_text().splitlines() if line.strip()]
compiled, audit = diagnostics("compile"), diagnostics("audit")
if any(x.get("severity") == "error" for x in compiled + audit):
    raise SystemExit("Lean returned an error diagnostic")
reports = [x["data"].strip() for x in audit if x.get("severity") == "information"
           and pathlib.Path(x.get("fileName", "")).name == "W140Audit.lean"
           and x.get("pos", {}).get("line") == 4 and x.get("pos", {}).get("column") == 0]
if len(reports) != 1:
    raise SystemExit("Missing or ambiguous kernel axiom report")
if reports[0] == "'OMA.solution' does not depend on any axioms":
    axioms = []
else:
    match = re.fullmatch(r"'OMA\.solution' depends on axioms:\s*\[([^\]]+)\]", reports[0], re.S)
    if not match:
        raise SystemExit("Unexpected kernel axiom report: " + reports[0])
    axioms = [s.strip() for s in match[1].split(",")]
if set(axioms) - {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit("The research proof uses additional axioms")
if any(x.get("severity") == "warning" for x in compiled + audit):
    raise SystemExit("Unexpected compiler or audit warning")
summary = {"kind": "research_kernel_only", "kernel": "accepted",
           "official_submission_verdict": "rejected", "official_reason": "file larger than 512 KiB",
           "target": os.environ["EXPECTED"], "theorem": "OMA.solution", "axioms": axioms,
           "compile_warnings": sum(x.get("severity") == "warning" for x in compiled),
           "audit_warnings": sum(x.get("severity") == "warning" for x in audit)}
(root / "research-verdict.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary))
PY

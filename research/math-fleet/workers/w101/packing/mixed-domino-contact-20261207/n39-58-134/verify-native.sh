#!/usr/bin/env bash
set -euo pipefail

top="$GITHUB_WORKSPACE"
src="$top/work/research/math-fleet/workers/w101/packing/mixed-domino-contact-20261207/n39-58-134"
results="$top/results"
mods="$RUNNER_TEMP/w101-39-module"
mkdir -p "$mods/OMAStatements" "$mods/OMAReductions" "$results"
cd "$top/formal"
test "$(cat lean-toolchain)" = leanprover/lean4:v4.33.1
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$MATHPIN"
lean --version | tee "$results/lean-version.txt"
grep -Fq 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$results/lean-version.txt"
test "$(git -C "$WS" rev-parse HEAD)" = "$BASE"
test "$(git -C "$WS" rev-parse HEAD:reductions/mo-314229.R1.lean)" = b07d4e2eddfa1a7713bb196003e7c4c083f3cd43
cp "$WS/statements/mo-314229.lean" "$mods/OMAStatements/S_mo_314229.lean"
cp "$WS/reductions/mo-314229.R1.lean" "$mods/OMAReductions/R_mo_314229_R1.lean"
export LEAN_PATH="$mods:$(lake env printenv LEAN_PATH)"
for name in OMAStatements/S_mo_314229 OMAReductions/R_mo_314229_R1; do
  lean --root="$mods" -o "$mods/$name.olean" "$mods/$name.lean" >> "$results/official-dependencies.log" 2>&1
done
cp "$src/Anchor58.lean" "$mods/Anchor58.lean"
lean --root="$mods" -DwarningAsError=true "$mods/Anchor58.lean" 2>&1 | tee "$results/Anchor58.log"
python3 - "$results/Anchor58.log" <<'PY'
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
for name in ("first_fits","complete"):
    pattern=rf"'W101\.MixedDomino39\.{name}' depends on axioms: \[([^\]]*)\]"
    hit=re.search(pattern,s)
    clean=f"'W101.MixedDomino39.{name}' does not depend on any axioms" in s
    if not clean and (not hit or not set(re.findall(r"[\w.]+",hit.group(1))) <= {"propext","Classical.choice","Quot.sound"}):
        raise SystemExit(f"missing or unexpected axiom report for {name}")
PY
if ! test -f "$results/full-witness.json"; then
  exit 0
fi

# Validate and check only the generated, unconditional proof against its original parent.
node "$src/render.mjs" "$results/full-witness.json" "$results/mo-314229.R1.H2.lean"
test "$(git -C "$WS" rev-parse HEAD:tools/batch_check.sh)" = bb2fc48d25c9e05cda7e87ff11004b4bedbbd901
test "$(jq -r '.meta.upstreamCommit' "$WS/data/catalog.json")" = "$FCPIN"
cd "$WS"
proof=proofs/mo-314229.R1.H2.lean
git sparse-checkout add "/$proof"
test ! -e "$proof"
mkdir -p proofs "$BC"
cp "$results/mo-314229.R1.H2.lean" "$proof"
python3 -I tools/lint.py "$proof" data/catalog.json > "$results/lint.json"
git config user.name "math-fleet Lean checker"
git config user.email "github-actions[bot]@users.noreply.github.com"
git add --sparse -- "$proof"
test "$(git diff --cached --name-only)" = "$proof"
git diff --cached --check
git commit -qm "Verify exact 39-oblong two-square solution"
candidate=$(git rev-parse HEAD)
git checkout --quiet --detach "$BASE"
test -z "$(git status --porcelain)"
test ! -e "$proof"
git cat-file commit "$candidate" > "$results/generated-commit.txt"
command -v bwrap >/dev/null || { sudo apt-get update -qq && sudo apt-get install -y -qq bubblewrap >/dev/null; }
sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0 || true
bwrap --unshare-all --die-with-parent --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 --proc /proc --dev /dev --tmpfs /tmp /usr/bin/true
unset LEAN_PATH
rc=0
bash tools/batch_check.sh commit "$BC/39" w101-mixed39-candidate "$candidate" > "$results/batch.stdout" 2>&1 || rc=$?
for f in verdict.json sandbox.log lint.log lint.json times diff.txt; do
  if test -f "$BC/39/$f"; then cp "$BC/39/$f" "$results/stock-$f"; fi
done
cat "$results/batch.stdout"
test "$rc" = 0
jq -e '.verdict == "accepted"' "$results/stock-verdict.json"

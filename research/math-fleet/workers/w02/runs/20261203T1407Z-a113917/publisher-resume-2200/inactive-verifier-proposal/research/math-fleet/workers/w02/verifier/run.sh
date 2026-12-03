#!/usr/bin/env bash
# Runs only on the job's dedicated ephemeral Ubuntu runner.
set -euxo pipefail
umask 022
evidence="$RUNNER_TEMP/w02-evidence"
runtime="$RUNNER_TEMP/w02-runtime"
scripts="$GITHUB_WORKSPACE/research/math-fleet/workers/w02/verifier"
mkdir -p "$evidence" "$runtime"
started=$(date -u +%FT%TZ)
record_exit() {
  exit_code=$?
  set +x
  printf 'start=%s\nend=%s\nexit=%s\n' "$started" "$(date -u +%FT%TZ)" "$exit_code" > "$evidence/run-status.txt"
}
trap record_exit EXIT
test "$GITHUB_REPOSITORY" = tharunekam/math-work
test "$GITHUB_REF" = refs/heads/research/math-fleet/w02
test "$GITHUB_EVENT_NAME" = push
python3 -I "$scripts/request.py" "$evidence"
proof_path=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["file"])' "$evidence/source.json")
proof_sha=$(sha256sum "$evidence/candidate.lean" | cut -d' ' -f1)
FC=9097e2f90e66d2f6244209cb1c07f7120d17ec53
MATHLIB=0df444a360eaa60ab8c11dca51a86af692955474
LEAN=819816b2e0a3bf405af45ae5c7af2491d8f5bee6
archive_sha=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
checker="$runtime/checker"
formal="$runtime/formal"
compiler="$runtime/lean-4.33.1-linux"
uname -a > "$evidence/host.txt"
cat /etc/os-release >> "$evidence/host.txt"
df -h "$runtime" >> "$evidence/host.txt"
printf 'repository=%s\nref=%s\nhead=%s\nrun_id=%s\nattempt=%s\n' \
  "$GITHUB_REPOSITORY" "$GITHUB_REF" "$GITHUB_SHA" "$GITHUB_RUN_ID" "$GITHUB_RUN_ATTEMPT" >> "$evidence/host.txt"
git --version >> "$evidence/host.txt"
docker version --format '{{.Server.Version}}' >> "$evidence/host.txt"

# Exactly the trusted canonical main resolved by this fetch. Populate all data and
# merged import sources up front so the checker needs no network.
git init -q "$checker"
git -C "$checker" remote add origin https://github.com/lefttosolve2/open-math-agents.git
git -C "$checker" sparse-checkout set --cone tools data statements reductions
git -C "$checker" fetch --quiet --no-tags --filter=blob:none --depth 1 origin refs/heads/main
git -C "$checker" checkout -q --detach FETCH_HEAD
git -C "$checker" rev-parse HEAD > "$evidence/upstream-commit.txt"
git -C "$checker" ls-tree HEAD tools data statements reductions > "$evidence/input-trees.txt"
git -C "$checker" ls-tree HEAD tools/check.sh tools/lint.py tools/oma_stage.lean tools/oma_audit.lean \
  tools/proof_checkout.py data/catalog.json > "$evidence/checker-blobs.txt"
test "$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["meta"]["upstreamCommit"])' "$checker/data/catalog.json")" = "$FC"
mkdir -p "$checker/proofs"
cp -- "$evidence/candidate.lean" "$checker/$proof_path"
stock=(bash tools/check.sh "$proof_path")
printf '%q ' "${stock[@]}" > "$evidence/command.txt"
printf '\n' >> "$evidence/command.txt"
if ! (cd "$checker" && python3 -I tools/lint.py "$proof_path" data/catalog.json) > "$evidence/lint.json"; then
  # Its lint gate returns before the stock script looks up formal-conjectures or runs Lean.
  check_rc=0
  (cd "$checker" && OMA_FC="$runtime/no-runtime" "${stock[@]}") \
    > "$evidence/verdict.json" 2> "$evidence/checker-stderr.log" || check_rc=$?
  printf '%s\n' "$check_rc" > "$evidence/checker-exit.txt"
  exit 1
fi
python3 -I - "$checker" "$evidence/lint.json" "$evidence/prerequisite.json" <<'PY'
import hashlib, json, pathlib, subprocess, sys
root, lint, out = map(pathlib.Path, sys.argv[1:])
prereq = json.loads(lint.read_bytes()).get("prerequisite")
entry = None
if prereq:
    raw = (root / prereq).read_bytes()
    committed = subprocess.check_output(["git", "-C", root, "rev-parse", f"HEAD:{prereq}"], text=True).strip()
    local = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if local != committed:
        raise SystemExit("The stock linter's prerequisite differs from its canonical commit")
    entry = {"path": prereq, "blob": committed, "sha256": hashlib.sha256(raw).hexdigest()}
out.write_text(json.dumps(entry, indent=2) + "\n")
PY

git init -q "$formal"
git -C "$formal" remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C "$formal" fetch -q --no-tags --depth 1 origin "$FC"
git -C "$formal" checkout -q --detach FETCH_HEAD
test "$(git -C "$formal" rev-parse HEAD)" = "$FC"
test "$(cat "$formal/lean-toolchain")" = leanprover/lean4:v4.33.1
python3 -I - "$formal/lake-manifest.json" "$MATHLIB" <<'PY'
import json, sys
packages = json.load(open(sys.argv[1]))["packages"]
assert [p["rev"] for p in packages if p["name"] == "mathlib"] == [sys.argv[2]]
PY
cp "$formal/lake-manifest.json" "$evidence/lake-manifest.json"
archive="$runtime/lean.tar.zst"
curl --fail --location --show-error --silent --retry 2 --connect-timeout 20 --max-time 1200 \
  https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst -o "$archive"
printf '%s  %s\n' "$archive_sha" "$archive" | sha256sum --check
tar --zstd -xf "$archive" -C "$runtime"
rm -- "$archive"
export PATH="$compiler/bin:$PATH"
lean --version | tee "$evidence/lean-version.txt"
grep -F "version 4.33.1," "$evidence/lean-version.txt"
grep -F "commit $LEAN," "$evidence/lean-version.txt"
lake --version > "$evidence/lake-version.txt"
(cd "$formal" && lake exe cache get && lake build FormalConjecturesUtil FormalConjecturesForMathlib)
python3 -I - "$formal" "$evidence/package-commits.json" <<'PY'
import json, pathlib, subprocess, sys
formal = pathlib.Path(sys.argv[1])
packages = json.loads((formal / "lake-manifest.json").read_text())["packages"]
seen = {}
for pkg in packages:
    cwd = formal / ".lake" / "packages" / pkg["name"]
    actual = subprocess.check_output(["git", "-C", cwd, "rev-parse", "HEAD"], text=True).strip()
    if actual != pkg["rev"]:
        raise SystemExit(f"Installed revision mismatch for {pkg['name']}")
    seen[pkg["name"]] = actual
pathlib.Path(sys.argv[2]).write_text(json.dumps(seen, indent=2, sort_keys=True) + "\n")
PY
git -C "$checker" diff --quiet HEAD -- tools data statements reductions
git -C "$formal" diff --quiet HEAD -- lakefile.toml lean-toolchain lake-manifest.json
printf '%s  %s\n' "$proof_sha" "$checker/$proof_path" | sha256sum --check

# An empty local image supplies no additional software. Only the host Ubuntu
# userspace, pinned toolchain, canonical checker and disposable formal tree are mounted.
# No runner socket, credentials, workspace, network, artifact path or host environment
# is visible to the Lean process. The host captures the stock JSON on stdout.
image=$(tar -cf - --files-from /dev/null | docker import -)
mounts=()
for item in /usr /bin /sbin /lib /lib64 /etc/passwd /etc/group /etc/ld.so.cache; do
  mounts+=(--volume "$item:$item:ro")
done
sandbox=(docker run --rm --init --network none --read-only
  --cap-drop ALL --security-opt no-new-privileges --pids-limit 1024
  --user "$(id -u):$(id -g)" --tmpfs /tmp:rw,exec,nosuid,nodev,mode=1777
  "${mounts[@]}" --volume "$checker:/checker:ro" --volume "$compiler:$compiler:ro"
  --volume "$formal:$formal:rw" --volume "$formal/.git:$formal/.git:ro"
  --volume "$formal/.lake/packages:$formal/.lake/packages:ro"
  --env "OMA_FC=$formal" --env "PATH=$compiler/bin:/usr/bin:/bin" --env HOME=/tmp
  --env LANG=C.UTF-8 --workdir /checker "$image")
# Test the same mount layout, UID, binaries, writable directories and immutable
# repository heads before a checker fault could be mistaken for a proof rejection.
timeout 30s "${sandbox[@]}" bash -euc '
  test "$(git rev-parse HEAD)" = "$1"
  test "$(git -C "$OMA_FC" rev-parse HEAD)" = "$2"
  test -r "$3" && test ! -w "$3"
  test -w "$OMA_FC/lakefile.toml" && test -w "$OMA_FC/.lake/build"
  test ! -w "$OMA_FC/.lake/packages" && test -w /tmp
  id; lean --version; lake --version; python3 --version
' bash "$(cat "$evidence/upstream-commit.txt")" "$FC" "$proof_path" > "$evidence/sandbox-smoke.log" 2>&1
check_rc=0
timeout --kill-after=30s 65m "${sandbox[@]}" "${stock[@]}" \
  > "$evidence/verdict.json" 2> "$evidence/checker-stderr.log" || check_rc=$?
printf '%s\n' "$check_rc" > "$evidence/checker-exit.txt"
printf '%s  %s\n' "$proof_sha" "$checker/$proof_path" | sha256sum --check
python3 -I - "$evidence" "$proof_path" "$check_rc" <<'PY'
import json, pathlib, sys
out, expected, code = pathlib.Path(sys.argv[1]), sys.argv[2], int(sys.argv[3])
if code or not (out / "verdict.json").stat().st_size:
    raise SystemExit(f"Official checker exit {code}; inspect verdict and stderr")
verdict = json.loads((out / "verdict.json").read_bytes())
if not (verdict.get("file") == expected and verdict.get("ok") is True and
        verdict.get("verdict") == "accepted" and verdict.get("errors") == []):
    raise SystemExit("The stock verdict did not accept the exact requested file")
PY

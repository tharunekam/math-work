#!/usr/bin/env bash
# Prepare a pinned selective Mathlib cache in a fresh working directory.
# Usage: bash prepare-selective-cache.sh /absolute/workdir Mathlib/Path/First.lean ...
# This stops before expanding the archives or launching the diagnostic kernel.
set -euo pipefail
if (( $# < 2 )); then echo "Supply a fresh working directory and at least one Mathlib source path." >&2; exit 2; fi
mkdir -p "$1"
work=$(cd "$1" && pwd)
shift
mkdir "$work/lean" "$work/mathlib" "$work/cache" "$work/tmp" "$work/logs"
export TMPDIR="$work/tmp"
export MATHLIB_CACHE_DIR="$work/cache"
export LEAN_NUM_THREADS=1
export PATH="$work/lean/bin:$PATH"
math_sha=0df444a360eaa60ab8c11dca51a86af692955474
lean_sha=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
archive="$work/tmp/lean-4.33.1-linux.tar.zst"
curl -fLsS --retry 3 'https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst' -o "$archive"
printf '%s  %s\n' "$lean_sha" "$archive" | sha256sum --check
tar --zstd -xf "$archive" --strip-components=1 -C "$work/lean" --wildcards \
  '*/bin/lean' '*/bin/lake' '*/bin/leantar' '*/bin/leanir' '*/lib/*.so*' \
  '*/lib/lean/*.olean*' '*/lib/lean/*.ir*'
rm "$archive"
lean --version | tee "$work/logs/lean-version.txt"
cd "$work/mathlib"
curl -fLsS --retry 3 "https://codeload.github.com/leanprover-community/mathlib4/tar.gz/$math_sha" |
  tar -xz --strip-components=1
git init --quiet -b main
git remote add origin https://github.com/leanprover-community/mathlib4
git fetch --quiet --depth=1 --filter=tree:0 origin "$math_sha"
git update-ref refs/heads/main FETCH_HEAD
test "$(git rev-parse HEAD)" = "$math_sha"

# The eight package directories and revisions come directly from the pinned manifest.
python3 - <<'PY' > "$work/logs/packages.tsv"
import json
packages = json.load(open("lake-manifest.json"))["packages"]
assert {p["name"] for p in packages} == {
    "Cli", "LeanSearchClient", "Qq", "aesop", "batteries", "importGraph", "plausible", "proofwidgets"
}
for p in packages:
    print(p["name"], p["url"], p["rev"], sep="\t")
PY
while IFS=$'\t' read -r package url rev; do
  directory=".lake/packages/$package"
  mkdir -p "$directory"
  git -C "$directory" init --quiet
  git -C "$directory" remote add origin "$url"
  git -C "$directory" fetch --quiet --depth=1 origin "$rev"
  git -C "$directory" checkout --quiet --detach FETCH_HEAD
  test "$(git -C "$directory" rev-parse HEAD)" = "$rev"
done < "$work/logs/packages.tsv"

cpu=$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')
taskset -c "$cpu" lake build +Cache.Main:olean > "$work/logs/cache-build.log" 2>&1
export LEAN_PATH="$(taskset -c "$cpu" lake env printenv LEAN_PATH)"
export LEAN_SRC_PATH="$(taskset -c "$cpu" lake env printenv LEAN_SRC_PATH)"
printf 'cd %q\n' "$work/mathlib" > "$work/runtime.env"
printf 'export PATH=%q:$PATH\n' "$work/lean/bin" >> "$work/runtime.env"
printf 'export LEAN_PATH=%q LEAN_SRC_PATH=%q MATHLIB_CACHE_DIR=%q LEAN_NUM_THREADS=1 TMPDIR=%q\n' \
  "$LEAN_PATH" "$LEAN_SRC_PATH" "$MATHLIB_CACHE_DIR" "$TMPDIR" >> "$work/runtime.env"
taskset -c "$cpu" lean -j1 --load-dynlib="$(lean --print-prefix)/lib/lean/libLake_shared.so" \
  --run Cache/Main.lean get- "$@" > "$work/logs/cache-download.log" 2>&1
printf 'Archive count: %s\n' "$(find "$MATHLIB_CACHE_DIR" -name '*.ltar' | wc -l)"
printf 'Source %s/runtime.env before using the runtime. Cache archives are in %s/cache.\n' "$work" "$work"

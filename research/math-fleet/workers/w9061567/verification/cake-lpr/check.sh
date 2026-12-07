#!/usr/bin/env bash
# Reproduce both full finite models and extract the third model directly from Target.lean.
set -euo pipefail
worker=$(git rev-parse --show-toplevel)
w="$worker/research/math-fleet/workers/w9061567"
result="$worker/verification-result/cake-lpr"
build=$(mktemp -d)
mkdir -p "$result"
cd "$build"
checker=033aad53d1733bd4b8ca41cf6f1b5fb5d84f8de2
git init -q cake
git -C cake fetch --no-tags --depth=1 https://github.com/tanyongkiam/cake_lpr.git "$checker"
git -C cake checkout -q --detach FETCH_HEAD
test "$(git -C cake rev-parse HEAD)" = "$checker"
(cd cake && sha256sum -c cake_lpr.sha256 && make) > "$result/build.log" 2>&1
git -C cake rev-parse HEAD > "$result/checker-commit.txt"
sha256sum cake/cake_lpr > "$result/checker.sha256"
uname -m > "$result/architecture.txt"
node --version > "$result/node-version.txt"
python3 --version > "$result/python-version.txt"
test "$(git hash-object "$w/Target.lean")" = 0874bb2ebc7f4506711fad1218140bb40dc46aa6
node "$w/independent/h3-exact-sat.mjs" --dimacs > exact.cnf
nice -n 10 node "$w/independent/h3-exact-sat.mjs" --lrat > exact.lrat
node "$w/independent/h3-exact-sat.mjs" --w93 --dimacs > canonical.cnf
nice -n 10 node "$w/independent/h3-exact-sat.mjs" --w93 --passes 21 --lrat > canonical.lrat
echo '23e84e4a40112aeffdc9f32f6595fc59554f19a8cc235c74b1275e8ded0c5770  exact.cnf' | sha256sum -c -
echo '964b1843381561e45d9c0819c7fbceb4c3d10d1f4cb5e9e5e47fca67c55a4b48  exact.lrat' | sha256sum -c -
echo '89838b10cd05729541e25bb1a9dfad50e302f7da21939c9117aa780b595dbe4d  canonical.lrat' | sha256sum -c -
python3 "$w/verification/cake-lpr/export-lean.py" "$w/Target.lean" "$build"
sha256sum {exact,canonical,embedded}.{cnf,lrat} > "$result/streams.sha256"
for name in exact canonical embedded; do
  echo "cake_lpr $name.cnf $name.lrat" > "$result/$name.command"
  head -n 1 "$name.cnf" > "$result/$name.dimacs-header"
  wc -lc "$name.lrat" > "$result/$name.lrat-size"
  rc=0
  nice -n 10 cake/cake_lpr "$name.cnf" "$name.lrat" > "$result/$name.stdout" 2> "$result/$name.stderr" || rc=$?
  printf '%s\n' "$rc" > "$result/$name.exit"
  cat "$result/$name.stdout"
  test "$rc" = 0
  grep -Fx 's VERIFIED UNSAT' "$result/$name.stdout"
done

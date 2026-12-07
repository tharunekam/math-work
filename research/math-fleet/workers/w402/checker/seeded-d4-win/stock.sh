#!/usr/bin/env bash
set -euo pipefail
export PATH="/usr/bin:$(cygpath -u "$W402_LEAN_BIN"):$PATH"
export LC_ALL=C.UTF-8
export LANG=C.UTF-8
export PYTHONUTF8=1
unset OMA_FC_TEMPLATE OMA_FC_SHARED_SOURCES OMA_CHECK_GIT_SOURCE
test "$(python3 -I -c 'import os; print(os.name)')" = posix
test "$(command -v timeout)" = /usr/bin/timeout
type -a bash python3 timeout lean lake | tee result/posix-programs.txt
canonical="$PWD/canonical"
formal="$PWD/formal"
here="$PWD/result"
test "$(git -C "$canonical" rev-parse HEAD:tools/check.sh)" = 6098833f653126b3398d5827a352e3c171291b22
test "$(git -C "$canonical" rev-parse HEAD:tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
git -C "$canonical" diff --exit-code HEAD
git -C "$canonical" rev-parse HEAD > "$here/clean-head.txt"
(cd "$formal" && lean --version) | tee "$here/lean-version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$here/lean-version.txt"
failed=0
for member in Leaf; do
  rel=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["files"][sys.argv[2]]["path"])' "$here/clean-tree.json" "$member")
  expected=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["files"][sys.argv[2]]["sha256"])' "$here/clean-tree.json" "$member")
  printf '%s  %s\n' "$expected" "$canonical/$rel" | sha256sum --check
  output="$here/$member-verdict.json"
  printf 'OMA_FC=%q timeout -k 20 3250 bash %q %q %q\n' "$formal" "$canonical/tools/check.sh" "$rel" "$output" > "$here/$member-command.txt"
  rc=0
  (cd "$canonical" && OMA_FC="$formal" timeout -k 20 3250 bash "$canonical/tools/check.sh" "$rel" "$output")     > "$here/$member-checker.log" 2>&1 || rc=$?
  printf '%d\n' "$rc" > "$here/$member.exit"
  cat "$here/$member-checker.log"
  if test -s "$output"; then
    cat "$output"
    python3 -I -c 'import base64,hashlib,json,sys; p=sys.argv[1]; raw=open(p,"rb").read(); print("W402_SEEDED_STOCK "+json.dumps({"sha256":hashlib.sha256(raw).hexdigest(),"base64":base64.b64encode(raw).decode()}))' "$output"
  fi
  if test "$rc" -ne 0 && test -d "$formal/.lake/build"; then
    diag="$formal/W402SeededLeafDiagnostic.lean"
    cp "$canonical/$rel" "$diag"
    printf '\n#print axioms OMA.solution\n' >> "$diag"
    rawrc=0
    (cd "$formal" && timeout -k 20 900 lake env lean -j1 W402SeededLeafDiagnostic.lean) > "$here/$member-diagnostic.stdout" 2> "$here/$member-diagnostic.stderr" || rawrc=$?
    printf '%d\n' "$rawrc" > "$here/$member-diagnostic.exit"
    head -c 12000 "$here/$member-diagnostic.stdout" || true
    head -c 12000 "$here/$member-diagnostic.stderr" || true
  fi
  if test "$rc" -ne 0 || ! python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["verdict"]=="accepted" and d["file"]==sys.argv[2]' "$output" "$rel"; then
    failed=1
  fi
done
exit "$failed"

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
test "$(git -C "$canonical" rev-parse HEAD:tools/check.sh)" = e3cc4141ebb9e7fa868aff1ba8fd2e33f6c2a26e
test "$(git -C "$canonical" rev-parse HEAD:tools/lint.py)" = 1de1860775096b64aa201a05483e73a5b8309d61
git -C "$canonical" diff --exit-code HEAD
git -C "$canonical" rev-parse HEAD > "$here/clean-head.txt"
(cd "$formal" && lean --version) | tee "$here/lean-version.txt"
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 "$here/lean-version.txt"
failed=0
member=Leaf
if [ "$LANE" = root ]; then member=Root; fi
for member in "$member"; do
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
    python3 -I -c 'import base64,hashlib,json,sys; p=sys.argv[1]; raw=open(p,"rb").read(); print("W402_CLEAN_MASKED_STOCK "+json.dumps({"sha256":hashlib.sha256(raw).hexdigest(),"base64":base64.b64encode(raw).decode()}))' "$output"
  fi
  if test "$rc" -ne 0; then
    diagnostic="$formal/W402StockDiagnostic.lean"
    cp "$canonical/$rel" "$diagnostic"
    printf '\n#print axioms OMA.solution\n' >> "$diagnostic"
    diagnostic_rc=0
    (cd "$formal" && timeout -k 20 900 lake env lean -j1 W402StockDiagnostic.lean) \
      >"$here/$member-diagnostic.stdout" 2>"$here/$member-diagnostic.stderr" || diagnostic_rc=$?
    printf '%d\n' "$diagnostic_rc" > "$here/$member-diagnostic.exit"
    head -c 16000 "$here/$member-diagnostic.stdout" || true
    head -c 8000 "$here/$member-diagnostic.stderr" || true
  fi
  if test "$rc" -ne 0 || ! python3 -I -c 'import json,sys; d=json.load(open(sys.argv[1])); assert d["verdict"]=="accepted" and d["file"]==sys.argv[2]' "$output" "$rel"; then
    failed=1
  fi
done
exit "$failed"

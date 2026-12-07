set -euo pipefail
R=$1;D="$R/efl595-H2-stock-v2"; FC=$(cat "$R/fast-formal-path.txt"); I='Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H2'; export PATH="$HOME/.elan/bin:$PATH"; F="proofs/$I.R1.H2.lean"; mkdir -p "$D"
for i in {1..60};do test -s "$D/Proof.lean" && break; sleep 2;done;test -s "$D/Proof.lean"
test "$(git hash-object "$D/Proof.lean")" = 3385032505c3689770ee5b13424f74ed31f5bf02
git clone -q --filter=blob:none --no-checkout --single-branch --depth=1 --branch w9061595-eleven-point-matching https://github.com/tharunekam/open-math-agents.git "$D/upstream"
cd "$D/upstream"; git sparse-checkout init --no-cone
{ printf '%s\n' /tools/ /data/catalog.json /lean-toolchain "/$F" "/reductions/$I.R1.lean"; python3 - "$R/efl595-registered/sources.json" <<'PY'
import json,sys
for mod,dig,src in json.load(open(sys.argv[1]))['sources']:print('/'+src)
PY
} | git sparse-checkout set --no-cone --stdin
git checkout -qb verify-matching-two origin/w9061595-eleven-point-matching
test -z "$(git ls-tree HEAD "$F")"
git rev-parse HEAD > "$D/base.txt";git rev-parse "HEAD:reductions/$I.R1.lean" > "$D/registered-parent-blob.txt"
mkdir -p proofs;cp "$D/Proof.lean" "$F";git add "$F";git -c user.name=tharunekam -c user.email=tharunekam@users.noreply.github.com commit -qm 'Prove the eleven-point matching-two coloring by cyclic palettes and verified relabelings'
git rev-parse HEAD^ HEAD HEAD^{tree} "HEAD:$F" > "$D/prospective-git-object-ids.txt"
date -u +%FT%TZ > "$D/start.txt"; if OMA_CHECK_GIT_SOURCE=1 OMA_FC="$FC" bash tools/check.sh "$F" "$D/verdict.json" > "$D/check.log" 2>&1; then echo 0 > "$D/status.txt";else echo $? > "$D/status.txt";fi;date -u +%FT%TZ > "$D/end.txt"
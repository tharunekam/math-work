set -euo pipefail
cd /tmp/w9061580
tip=$(jq -r .sha fork-commit.json)
base=$(jq -r '.parents[0]' fork-commit.json)
file=$(jq -r .file stock-cache-verdict.json)
repo=/tmp/w9061580/publication-check
if ! test -d "$repo/.git"; then
  git clone --single-branch --depth=2 --filter=blob:none --no-checkout --branch submission/w9061580-erdos107-fifteen https://github.com/tharunekam/open-math-agents.git "$repo"
fi
git -C checker sparse-checkout list >publication-sparse.txt
git -C "$repo" sparse-checkout set --no-cone --stdin <publication-sparse.txt
git -C "$repo" checkout --detach "$tip"
test "$(git -C "$repo" rev-parse HEAD^)" = "$base"
test "$(git -C "$repo" diff --name-only HEAD^ HEAD)" = "$file"
cmp CacheFull.lean "$repo/$file"; sha256sum "$repo/$file"
git -C "$repo" diff --stat HEAD^ HEAD
export PATH="/tmp/w9061580/lean-4.33.1-linux/bin:$PATH"
cd "$repo"
python3 -I tools/lint.py "$file" data/catalog.json >/tmp/w9061580/publication-lint.json
time -p env OMA_FC=/tmp/w9061580/formal bash tools/check.sh "$file" /tmp/w9061580/publication-verdict.json >/tmp/w9061580/publication-checker-stdout.log
jq -c '{ok,verdict,reason,target}' /tmp/w9061580/publication-verdict.json
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
for f in producer verifier hyper hyperverify; do
  g++ -std=c++20 -O3 "$src/$f.cpp" -o "$f"
done
./producer > producer.tsv
./verifier > verifier.tsv
python3 "$src/compare.py"
./hyper > hyper.tsv
./hyperverify > hyperverify.tsv
python3 "$src/compare_hyper.py"
python3 - "$src" <<'PY'
import sys, pathlib, json, hashlib
s=pathlib.Path(sys.argv[1])
r=json.loads((s/'RECEIPT.json').read_text())
graph=[x.split(' v=')[0] for x in pathlib.Path('producer.tsv').read_text().splitlines() if 'hit=1' in x]
hyper=[x.split(' v=')[0] for x in pathlib.Path('hyper.tsv').read_text().splitlines()]
assert graph==hyper==(s/'survivors.tsv').read_text().splitlines()
assert all('hit=0' in x for x in pathlib.Path('hyper.tsv').read_text().splitlines())
for name, expected in r['source_sha256'].items():
    assert hashlib.sha256((s/name).read_bytes()).hexdigest()==expected
for name,expected in [('producer.tsv',r['graph']['output_sha256']),('hyper.tsv',r['hypergraph']['producer_sha256']),('hyperverify.tsv',r['hypergraph']['verifier_sha256'])]:
    assert hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest()==expected
print('end-to-end source, survivor-key and output hash replay passed')
PY

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cxx=${CXX:-g++}
"$cxx" -O3 -std=c++20 triple_rank3.cpp -o "$build/pair"
"$cxx" -O3 -std=c++20 triple_hyper.cpp -o "$build/hyper"
"$cxx" -O3 -std=c++20 verify_triple_rank3.cpp -o "$build/verify"
"$build/pair" > "$build/pair.tsv" 2> "$build/pair.log"
"$build/hyper" > "$build/hyper.tsv" 2> "$build/hyper.log"
"$build/verify" > "$build/verify.tsv"
cat "$build/pair.log" "$build/hyper.log"
python3 - "$build" <<'PY'
import hashlib, pathlib, re, sys
p=pathlib.Path(sys.argv[1])
assert (p/'pair.log').read_text().strip() == 'rows=209 degenerate=15 excluded=0 survivors=194 nodes=6616'
assert (p/'hyper.log').read_text().strip() == 'rows=209 degenerate=15 excluded=194 survivors=0'
assert len((p/'pair.tsv').read_text().splitlines()) == 194
assert (p/'verify.tsv').read_text().splitlines()[-1] == 'rows=209 degenerate=15 excluded=194'
pat=re.compile(r'^(\d+ \d+ \d+ \d+ \d+) v=(\d+) triples=(\d+) forbidden=(\d+).* nodes=(\d+) hit=0$')
def read(name):
    rows={}
    for line in (p/name).read_text().splitlines():
        if line.startswith('rows='): continue
        m=pat.fullmatch(line); assert m, line
        key=tuple(map(int,m[1].split())); assert key not in rows
        rows[key]=tuple(map(int,m.groups()[1:4]))
    return rows
x,y=read('hyper.tsv'),read('verify.tsv')
assert x==y and len(x)==194
assert sum(v[1] for v in x.values())==11592000
assert sum(v[2] for v in x.values())==2495827
expected={'hyper.tsv':'448504d0ed65de11a28b0d0ac805b28868dc34e234d91eb12e48e1298a7ef342','verify.tsv':'4921bde069d2035297a3e6359d09fb7fcd2bf707c6b52498d4de4dd8fca1b0c3'}
for name,digest in expected.items():
    actual=hashlib.sha256((p/name).read_bytes()).hexdigest()
    print(name,actual); assert actual==digest
print('Exact 194-case agreement; 11,592,000 pair-compatible triples; 2,495,827 forbidden triples; zero surviving 32-sets.')
PY

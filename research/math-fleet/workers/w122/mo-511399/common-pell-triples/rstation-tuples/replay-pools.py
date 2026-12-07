#!/usr/bin/env python3
"""Replay every finite point pool and compare the complete row receipts."""
import base64
import gzip
import hashlib
import os
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
os.chdir(base)
def run(args):
    subprocess.run(args,check=True)
def same(actual,expected):
    assert Path(actual).read_bytes()==Path(expected).read_bytes(),(actual,expected)

run([sys.executable,'replay.py'])
run([sys.executable,'rstation-extra-point.py'])
run([sys.executable,'rstation-group-prepare.py'])
expected=gzip.decompress(base64.b64decode(Path('sextuple-radius2-rows.tsv.gz.b64').read_bytes()))
assert hashlib.sha256(expected).hexdigest()=='6b47105343659749e549265962ee0911a7e98ba2c6e41c24c8cb2ff561b05e8d'
run(['./rstation-group-general','rstation-group-input.tsv','rstation-radius2','2'])
assert Path('rstation-radius2-rows.tsv').read_bytes()==expected
assert Path('rstation-radius2-skips.tsv').read_bytes()==b''

edge_ids=set()
for line in expected.decode().splitlines():
    row=list(map(int,line.split()))
    if row[6]>0:edge_ids.add(row[0])
assert len(edge_ids)==1105
selected={19216,19623,21880,26734,31940}
with open('rstation-group-input.tsv') as source,open('rstation-edge-input.tsv','w') as edges,open('rstation-rich-input.tsv','w') as rich:
    for line in source:
        number=int(line.split()[0])
        if number in edge_ids:edges.write(line)
        if number in selected:rich.write(line)

run(['g++','-O2','-std=c++17','rstation-group-reduced.cpp','-lgmpxx','-lgmp','-o','rstation-group-reduced'])
for input_name,prefix,radius,receipt in [
    ('rstation-almost-input.tsv','rstation-almost-reduced-radius6',6,'almost-reduced-radius6-expected.tsv'),
    ('rstation-edge-input.tsv','rstation-edge-reduced-radius6',6,'edge-reduced-radius6-expected.tsv'),
    ('rstation-rich-input.tsv','rstation-rich-reduced-radius10',10,'selected-reduced-radius10-expected.tsv')
]:
    run(['./rstation-group-reduced',input_name,prefix,str(radius)])
    same(prefix+'-rows.tsv',receipt)
    assert Path(prefix+'-skips.tsv').read_bytes()==b''
assert Path('rstation-almost-reduced-radius6-hits.tsv').read_bytes()==b''
same('rstation-edge-reduced-radius6-hits.tsv','reduced-positive-models.tsv')
same('rstation-rich-reduced-radius10-hits.tsv','reduced-positive-models.tsv')
run(['node','verify-fixed-fibers.mjs'])
print('Every finite pool, row receipt, original square and fixed-model list passed.')

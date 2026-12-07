"""Materialize the D112 conditional ledger including the 27 capacity witnesses.

Run node ../translated-closure.mjs four-shorts waves.json before-capacity.bin,
then python3 prepare-ledger.py before-capacity.bin final.bin.
"""
import argparse
import hashlib
import json
from pathlib import Path
import runpy

def main(inp,out):
    parent=Path(__file__).resolve().parents[1]
    base=next(p for p in parent.parents if p.name=='positive-323')
    prior=json.loads((parent/'translated-and-native-union.json').read_bytes())
    proof=json.loads((parent/'plane-capacity.json').read_bytes())
    runpy.run_path(str(parent/'replay-plane-capacity.py'))['main'](proof,prior,base)
    raw=bytearray(inp.read_bytes())
    assert len(raw)==3481*2187 and hashlib.sha256(raw).hexdigest()=='87eeb3df3490dadedd89f609e6fa4f305490bac291370d27f876ab9c3e128594'
    total=0
    for c in proof['marks']:
        f=c['marked_plane'];points={c['component_start'],*(e[2] for e in c['tree'])}
        assert len(points)==c['component_count']
        for x in points:
            i=f*2187+x;assert raw[i]==0;raw[i]=2;total+=1
    assert total==888 and hashlib.sha256(raw).hexdigest()=='1b8c63785ab6fa848447af43d4cf6cb23f6ac89bf3809e273b5a2bb3a2127fd1'
    with out.open('xb') as stream:stream.write(raw)
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('input',type=Path);parser.add_argument('output',type=Path)
    a=parser.parse_args();main(a.input,a.output)

"""Reconcile increasing-budget projections and check every returned ordinate against the original seed."""
from collections import Counter
from math import prod
from pathlib import Path
import gzip
import hashlib
import json
import sys


def rows(path):
    return [json.loads(line) for line in Path(path).read_text().splitlines()]


def verify(seed_path, inputs, out):
    expected = {}
    for u,v,w,marks in rows(seed_path):
        key = (u*v-1,u*w-1,v*w-1)
        assert key not in expected
        expected[key] = marks
    known = {}
    for path in inputs:
        for row in rows(path):
            if row['status'] != 'completed':
                continue
            key=tuple(row['abc'])
            assert key in expected and int(row['bound'])==10**40
            marks=row['marks']
            assert [item for item in marks if item[0]<=96] == expected[key]
            assert all(prod(1+a*x for a in key)==y*y for x,y in marks)
            if key in known:
                assert marks==known[key]['marks']
            known[key]=row
    missing=set(expected)-set(known)
    print('models',len(expected),'completed',len(known),'unresolved',len(missing),'histogram',dict(Counter(len(r['marks']) for r in known.values())),flush=True)
    if missing:
        return False
    raw=''.join(json.dumps(known[key],separators=(',',':'))+'\n' for key in sorted(known)).encode()
    Path(out).write_bytes(gzip.compress(raw,mtime=0))
    print('sha256_uncompressed',hashlib.sha256(raw).hexdigest(),'bytes',len(raw))
    return True


if __name__=='__main__':
    ok=verify(sys.argv[1],sys.argv[3:],sys.argv[2]);sys.exit(0 if ok else 1)

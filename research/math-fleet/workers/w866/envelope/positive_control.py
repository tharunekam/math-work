"""Independently verify the eight Singer supplements with exact integer sums."""
import csv, hashlib, json
from itertools import combinations, combinations_with_replacement
from pathlib import Path
here=Path(__file__).resolve().parent
bases=json.loads((here/"singer-bases.json").read_bytes())
rows=list(csv.DictReader((here/"extra4.csv").open()))
expected={114,115,116,117,118,119,141,200}
assert {int(r["m"]) for r in rows}==expected and len(rows)==len(expected)
def verify(row):
    q,m,d,start,w=map(int,(row[k] for k in ("q","m","d","start","width")))
    base=bases[str(q)]
    assert base["modulus"]==q*q+q+1
    mod=base["modulus"]
    a=sorted(x*d%mod for x in base["marks"])
    lifted=(a+[x+mod for x in a])[start:start+m]
    ys=[n-lifted[0]+1 for n in lifted]
    assert len(ys)==m and ys[0]==1 and ys[-1]==w and w<=(m-4)**2
    assert len({y-x for x,y in combinations(ys,2)})==m*(m-1)//2
    assert len({y+x for x,y in combinations_with_replacement(ys,2)})==m*(m+1)//2
    return hashlib.sha256((','.join(map(str,ys))+'\n').encode()).hexdigest()
out={r['m']:verify(r) for r in rows}
for k in ('width','start'):
    row=dict(rows[0]);row[k]=str(int(row[k])+1)
    try:verify(row)
    except AssertionError:pass
    else:raise RuntimeError(k+" mutation passed")
print(json.dumps({'status':'passed','coordinate_hashes':out,'rejected_mutations':['width+1','start+1']},indent=2))

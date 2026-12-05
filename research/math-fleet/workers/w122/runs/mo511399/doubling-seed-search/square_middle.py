"""Derive the unbounded-input middle-square result from the full square-pair census."""
import hashlib,json,sys
from math import isqrt
from pathlib import Path
p=Path(sys.argv[1]);raw=(p/'extended.tsv').read_bytes()
receipt=json.loads((p/'receipt.json').read_text())
assert hashlib.sha256(raw).hexdigest()==receipt['sha256']['extended.tsv']
hist=(p/'extended.hist').read_bytes()
assert hashlib.sha256(hist).hexdigest()==receipt['sha256']['extended.hist']
histogram={int(k):int(v) for k,v in (s.split() for s in hist.decode().splitlines())}
assert sum(histogram.values())==4999999 and max(histogram)==2
rows=[]
for line in raw.decode().splitlines():
    p0,q,*xx=map(int,line.split())
    assert p0==1 and len(xx)==2 and len(set(xx))==2
    if 7<=q<=4999999 and q%4==3:
        v=(q-3)//4
        assert v in xx
        for x in xx:
            n=(1+x)*(1+q*q*x); assert isqrt(n)**2==n
        other=next(x for x in xx if x!=v)
        mid=1+(q+1)*other
        assert isqrt(mid)**2!=mid
        rows.append([v,q,other])
assert len(raw.decode().splitlines())==histogram[2]
print(json.dumps({'other_candidate_rows':rows,'other_input_count':len(rows),
      'source_sha256':hashlib.sha256(raw).hexdigest(),'histogram':histogram,
      'parameters_checked':1249999,'other_middle_square_hits':[]},indent=2))

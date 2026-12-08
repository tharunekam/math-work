"""Reconstruct each coloring and each independent lower bound in the full census."""
from collections import Counter
from pathlib import Path
import gzip, hashlib, json, sys
from capacity import classify
root=Path(__file__).resolve().parent
parent=Path(sys.argv[1]) if len(sys.argv)>1 else root.parent/'sharp-colorings.tsv.gz'
raw=parent.read_bytes()
assert hashlib.sha256(raw).hexdigest()=='c693303ee64e2a74dcce5390bc8d426e499ce4df3a8335801529a3591f5bb9ff'
c=json.loads((root/'degree-ten-certificates.json').read_text())
hist=Counter();remaining=[]
for row in gzip.decompress(raw).decode().splitlines():
    key,upper,colors=row.split();upper=int(upper)
    large=list(map(int,key.split(',')))
    pairs=[edge for i in range(13) for j in range(i)
           if all(((edge:=1<<i|1<<j)&m)!=edge for m in large)]
    es=sorted(large+pairs)
    degrees=[sum(e>>v&1 for e in es) for v in range(13)]
    lower=max(degrees)
    if key in c['ten_colors']:
        colors=c['ten_colors'][key];upper=10
    assert len(colors)==len(es)
    used=[0]*upper
    for m,digit in zip(es,colors):
        d=int(digit,16);assert d<upper and not (used[d]&m)
        used[d]|=m
    if key in c['excludes_ten']:
        how,*args=c['excludes_ten'][key]
        if how=='odd':
            S,excess=args
            assert sum((m&S).bit_count()//2 for m in es)-10*(S.bit_count()//2)==excess>0
        elif how=='capacity':
            cap,ordinary=args
            cs=classify(large,10)
            assert cs['maximum_ordinary_capacity']==cap<ordinary==len(pairs)
            A=7|25|1034|1044|2060|3073
            B=8191^A
            load=lambda m: 2*(m&A).bit_count()+(m&B).bit_count()
            assert load(8191)==20 and sum(load(m)//3 for m in es)==61>10*(load(8191)//3)
        else:
            raise ValueError(how)
        lower=max(lower,11)
    if upper==12:
        hub=next(v for v in range(13) if sum(m>>v&1 for m in large)==6)
        tips=8191^(1<<hub)
        extra=[m for m in large if not (m>>hub&1)]
        assert len(extra)==1 and (extra[0]&tips).bit_count()%2==1
        assert all((m&tips).bit_count()==2 for m in es if m!=extra[0])
        assert all(degrees[v]==11 for v in range(13) if tips>>v&1 and not (extra[0]>>v&1))
        lower=12
    if lower==upper:
        hist[lower]+=1
    else:
        remaining.append({'masks':key,'lower':lower,'upper':upper})
assert sorted(x['masks'] for x in remaining)==sorted(c['remaining'])
assert sum(hist.values())+len(remaining)==19748
print(json.dumps({'exact':hist,'remaining':remaining,'model_count':19748},indent=2))

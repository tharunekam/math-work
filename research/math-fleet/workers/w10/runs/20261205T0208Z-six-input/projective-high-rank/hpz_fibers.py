"""All HPZ integer abscissas on the outer component through 10^120, using the fixed-difference norm equation."""
from pathlib import Path
import sys,json
from math import isqrt,prod
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'signature/prerequisites'))
from pell_fibers import records,factors,squarefree_choices

a,b,c=-3556701,1860282,1696419
k=b-a;limit=10**120
ds=squarefree_choices(factors(abs((a-c)*(b-c))))
counts={};hits={}
for d in ds:
    total=0
    for U,V in records(d,k,factors(k),2*limit-a-b):
        total+=1
        if V%2 or (U+a+b)%2:continue
        t=(U+a+b)//2
        if t<=b or (t-c)%d:continue
        h=(t-c)//d
        if isqrt(h)**2!=h:continue
        val=(t-a)*(t-b)*(t-c);y=isqrt(val)
        assert y*y==val
        hits[t]=y
    counts[d]=total
print(json.dumps(dict(abc=[a,b,c],bound=str(limit),classes=ds,normCounts=counts,outer=sorted(hits.items())),separators=(',',':')))

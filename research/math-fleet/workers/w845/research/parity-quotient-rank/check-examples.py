from math import gcd,isqrt
from pathlib import Path
import json
here=Path(__file__).resolve().parent
for q in (65521,1000003):
    assert all(q%j for j in range(2,isqrt(q)+1))
assert 17**17<(65521*1000003)**2
for v in json.loads((here/"examples.json").read_text()):
    n=v["depth"]
    a=[1]+[1 if s=="+" else -1 for s in v["raw"]]
    c=[1]+[{"-":-1,"+":1,"0":0}[s] for s in v["target"]]
    p,q=v["p"],v["q"]
    assert len(a)==len(c)==n+1 and q[0]==1 and len(q)==len(p)==v["degree"]+1
    e,o=a[::2],a[1::2]
    for j in range(len(o)):
        assert sum(q[k]*o[j-k]-p[k]*e[j-k] for k in range(min(len(q),j+1)))==0
    parity=[1]+[0]*n
    for w in range(1,10):
        for i in range(w,n+1):parity[i]^=parity[i-w]
    assert all((x!=0)==bool(parity[i]) for i,x in enumerate(c))
    def ghost(x):
        u=[0]
        for j in range(1,len(x)):
            u.append(j*x[j]-sum(x[k]*u[j-k] for k in range(1,j)))
        return u
    f,g=ghost(a),ghost(c)
    assert all(f[j]==g[j] for j in range(1,n+1) if gcd(j,210)==1)
    print("exact finite approximation and ghost witness",v["degree"],n)

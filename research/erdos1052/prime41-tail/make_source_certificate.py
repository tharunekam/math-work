"""Create elementary witnesses for the ordinary-support closure below 10^12."""
import json
from pathlib import Path
from sympy import factorint,isprime,n_order
P=Path(__file__).parent; N=10**12
A={1303,3301,3361,8191}
def forms(S):
    partial={1}
    for p in sorted(S):
        partial.update(p*x for x in tuple(partial) if 2*p*x<=N+1)
    vals=set()
    for x in partial:
        m=2*x
        while m<=N+1:
            k=m
            while k<=N+1:
                if k-1>18128:vals.add(k-1)
                k*=41
            m*=2
    return vals
keep=A.copy()
while True:
    vals=forms(keep)
    new={p for p in vals if isprime(p)}-keep
    if not new:break
    keep.update(new)
rows=[]
for p in sorted(keep-A):
    m=int(n_order(4,p));w=int(n_order(41,p))
    rows.append([p,m,list(map(int,factorint(m))),w])
composite=[]
for n in sorted(vals-keep):
    f=next(iter(factorint(n)))
    assert 1<f<n and n%f==0
    composite.append([n,int(f)])
data={'cutoff':N,'prime_candidates':rows,'proper_divisors':composite}
(P/'source-certificate.json').write_text(json.dumps(data,separators=(',',':'))+'\n')

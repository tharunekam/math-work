"""Intersect valid local classes, using an exact finite group quotient at good primes."""
import ast
import itertools
import json
import sys
from functools import reduce
from operator import xor
from pathlib import Path

def digits(a,orders):
    out=[]
    for order in orders:
        a,r=divmod(a,order);out.append(r)
    assert not a
    return out

def index(v,orders,rels):
    v=[*v,*[0]*(len(orders)-len(v))]
    for i in range(len(v)-1,-1,-1):
        q,v[i]=divmod(v[i],orders[i])
        a=rels[i]
        for j in range(i):
            a,s=divmod(a,orders[j])
            v[j]=v[j]+q*s
        assert not a
    z=0
    for i in reversed(range(len(v))):z=z*orders[i]+v[i]
    return z

def body(bound):
    fake=[20,11,3,97,99,0]
    dat=[ast.literal_eval(l[5:]) for l in Path('local8.txt').read_text().splitlines() if l.startswith('GEN8 ')]
    cols=[z[1] for z in dat];assert len(cols)==6
    obs=[]
    for l in Path('good8.txt').read_text().splitlines():
        if not l.startswith('GOOD '):continue
        p,M,n,m,orders,rels,loc,allowed=ast.literal_eval(l[5:])
        total=n//m; powers=[digits(a,orders) for a in range(total)]
        H={index([bound*z for z in v],orders,rels) for v in powers}
        keep={index([u+v for u,v in zip(powers[a],powers[h])],orders,rels) for a in allowed for h in H}
        if len(keep)<total:obs.append((p,orders,rels,total,keep))
    late=0;fst=0;F=[];trace=[]
    for a in itertools.product(range(bound),repeat=6):
        if reduce(xor,[(v%2)*m for v,m in zip(a,fake)]) not in (29,117):continue
        if (a[0]-a[3])%4 or (a[1]-a[2]-a[4])%4:continue
        fst+=1
        if sum(v*w[0] for v,w in zip(a,cols))%4!=1 or sum(v*w[1] for v,w in zip(a,cols))%2:continue
        late+=1; F.append(a)
    for p,o,r,total,allowed in sorted(obs,key=lambda x:len(x[-1])/x[-2]):
        F=[a for a in F if index(a,o,r) in allowed]
        trace.append([p,total,len(allowed),len(F)])
    return dict(modulus=bound,after3=fst,after2=late,good_trace=trace,surviving=F)
if __name__=='__main__':
  print(json.dumps(body(int(sys.argv[1]))))

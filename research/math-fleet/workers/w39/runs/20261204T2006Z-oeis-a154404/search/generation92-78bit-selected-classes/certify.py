"""Standalone integer certification of the unique g92 minimum.
Generation uses SymPy only for finding factors; verification uses stdlib only.
"""
import json, math, sys
from pathlib import Path
N = 305913230745873407330323
SHIFTS = [4014,1134903212,5527939710579602,160519011169439240,216034708693415286,26925748508234290770854,39044429911904443959242,298611126818977066918554,298611126818977066919982,298611126818977066923414]
PRIMES = {N-s for s in SHIFTS}

def pairs():
    f=[0,1]
    while f[-1]+1+3<=N:
        f.append(f[-1]+f[-2])
    c=[]
    t=1
    while (v:=math.comb(2*t,t)//(t+1))+1+3<=N:
        c.append((t,v));t+=1
    return [(i,j,N-x-y) for i,x in enumerate(f) if i>=2 for j,y in c if x+y+3<=N]

def build():
    from sympy import factorint
    nodes={}
    def visit(p):
        if p==2 or str(p) in nodes:return
        fac={int(q):int(e) for q,e in factorint(p-1).items()}
        assert math.prod(q**e for q,e in fac.items())==p-1
        for q in fac:visit(q)
        a=2
        while pow(a,p-1,p)!=1 or any(math.gcd(pow(a,(p-1)//q,p)-1,p)!=1 for q in fac):
            a+=1;assert a<p
        nodes[str(p)]=[a,[[q,e] for q,e in sorted(fac.items())]]
    for p in sorted(PRIMES):visit(p)
    Path('lucas.json').write_text(json.dumps(nodes,sort_keys=True,separators=(',',':'))+'\n')

def verify():
    nodes=json.loads(Path('lucas.json').read_text())
    proved={2}
    def prove(p):
        if p in proved:return
        assert p>2 and p%2==1
        a,fac=nodes[str(p)]
        assert 1<a<p and len({q for q,e in fac})==len(fac)
        assert all(2<=q<p and e>=1 for q,e in fac)
        assert math.prod(q**e for q,e in fac)==p-1
        for q,e in fac:prove(q)
        assert pow(a,p-1,p)==1
        assert all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fac)
        proved.add(p)
    for p in PRIMES:prove(p)
    assert proved=={2}|{int(p) for p in nodes}
    data=pairs();residuals={p for i,j,p in data}
    assert len(data)==4855 and len(residuals)==4846 and PRIMES<=residuals
    ps=[p for p in range(3,4094,2) if all(p%d for d in range(3,math.isqrt(p)+1,2))]
    counts=dict(even=0,divisor=0,fermat=0,prime=0)
    for n in sorted(residuals):
        assert n>4093
        if n%2==0:counts['even']+=1
        elif n in PRIMES:counts['prime']+=1
        elif any(n%p==0 and p<n for p in ps):counts['divisor']+=1
        else:
            assert any(pow(a,n-1,n)!=1 for a in range(2,100))
            counts['fermat']+=1
    hits=[(i,j,p) for i,j,p in data if p in PRIMES]
    assert len(hits)==10
    print('N',N,'indexed pairs',len(data),'distinct residuals',len(residuals),'counts',counts,'Lucas non-base nodes',len(nodes))
    for i,j,p in hits:print(i,j,p)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    elif sys.argv[1]=='verify':verify()
    else:raise ValueError('build or verify')

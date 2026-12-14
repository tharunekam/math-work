#!/usr/bin/env python3
"""G90 exact minimizer certificates. The make step needs SymPy for factoring.
The verify step uses only Python integer arithmetic and the committed Lucas
certificate, with no bounded-base completeness or probable-prime assumption.
"""
from collections import Counter
from math import comb, gcd, prod, isqrt
from pathlib import Path
import sys


def read_minima(path):
    rows=[]
    for line in Path(path).read_text().splitlines():
        n,d,k,h=line.split('\t'); shifts=list(map(int,h.split(',')))
        assert len(shifts)==int(d) and len(set(shifts))==len(shifts)
        rows.append((int(n),int(k),shifts))
    return rows


def make(rows,path):
    from sympy import factorint
    nodes={2:(0,{})}
    def prove(p):
        if p in nodes: return
        fs={int(q):int(e) for q,e in factorint(p-1).items()}
        assert prod(q**e for q,e in fs.items())==p-1
        for q in fs: prove(q)
        for a in range(2,p):
            if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fs):
                nodes[p]=(a,fs); return
        raise RuntimeError('no Lucas witness')
    for n,_,shifts in rows:
        for h in shifts: prove(n-h)
    with open(path,'w') as fp:
        for p,(a,fs) in sorted(nodes.items()):
            print(p,a,','.join(f'{q}:{e}' for q,e in sorted(fs.items())),sep='\t',file=fp)


def strong_composite(p,a):
    if gcd(a,p)!=1: return True
    d=p-1; k=0
    while d%2==0: d//=2; k+=1
    x=pow(a,d,p)
    if x in (1,p-1): return False
    for _ in range(k-1):
        x=x*x%p
        if x==p-1: return False
    return True


def verify(rows,path):
    certified=set()
    for line in Path(path).read_text().splitlines():
        p,a,f=line.split('\t'); p=int(p); a=int(a)
        assert p not in certified
        if p==2:
            assert a==0 and not f
        else:
            fs=[tuple(map(int,z.split(':'))) for z in f.split(',')]
            assert p>2 and p%2 and 1<a<p and all(q in certified and e>0 for q,e in fs)
            assert len({q for q,e in fs})==len(fs)
            assert prod(q**e for q,e in fs)==p-1
            assert pow(a,p-1,p)==1
            assert all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in fs)
        certified.add(p)
    ps=[p for p in range(3,1022,2) if all(p%d for d in range(2,isqrt(p)+1))]
    totals=Counter()
    for n,k,shifts in rows:
        f=[0,1]
        while f[-1]<=n: f.append(sum(f[-2:]))
        c=[1]; t=1
        while (v:=comb(2*t,t)//(t+1))<=n: c.append(v); t+=1
        pairs=[(s,t,f[s]+c[t]) for s in range(2,len(f)) for t in range(1,len(c)) if f[s]+c[t]<=n-3]
        roots={n-h for h in shifts}; assert roots<=certified and all(p>=3 and p%2 for p in roots)
        cls=Counter(); actual=set(); witnesses=[]
        for h in sorted({h for s,t,h in pairs}):
            p=n-h
            if p%2==0: cls['even']+=1
            elif p in roots: cls['prime']+=1; actual.add(h)
            elif any(p>q and p%q==0 for q in ps): cls['divisor']+=1
            elif any(gcd(a,p)==1 and pow(a,p-1,p)!=1 for a in (2,3,5,7,11,13,17,19,23,29,31,37,41)):
                cls['fermat']+=1
            elif any(a<p and strong_composite(p,a) for a in (2,3,5,7,11,13,17,19,23,29,31,37,41)):
                cls['strong']+=1
            else: raise AssertionError(('unclassified residual',n,p))
        for s,t,h in pairs:
            if h in actual: witnesses.append((s,t,n-h))
        assert actual==set(shifts) and len(witnesses)==k
        assert sum(cls.values())==len({h for s,t,h in pairs})
        totals.update(cls)
        print('target',n,'pairs',len(pairs),'distinct',sum(cls.values()),'classes',sorted(cls.items()),'indexed',len(witnesses))
        for s,t,p in witnesses: print('witness',s,t,p)
    print('totals',sorted(totals.items()),'lucas_nodes_including_two',len(certified))


if __name__=='__main__':
    rows=read_minima(sys.argv[2]); path=sys.argv[3]
    if sys.argv[1]=='make': make(rows,path)
    elif sys.argv[1]=='verify': verify(rows,path)
    else: raise SystemExit('make or verify')

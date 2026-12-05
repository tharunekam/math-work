"""Rational group combinations on two published families with four marked integer inputs."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import isqrt, prod
from pathlib import Path
import gzip
import json

def family(name,k):
    if name=='sadowski':
        b=k*k+2
        c=(k*k+1)*(k**3-k*k+2*k-1)*(k**3+k*k+2*k+1)
        xs=[k*k+1,k*(k-1)*(k*k-k+2),k*(k+1)*(k*k+k+2),k**6+2*k**4+k*k-2]
    else:
        b=k**4-3*k*k+1
        c=k**6-7*k**4+13*k*k-3
        xs=[k*k-5,k*k-1,k**4-2*k**3-3*k*k+6*k-1,k**4+2*k**3-3*k*k-6*k-1]
    assert 1<b<c and len(set(xs))==4 and min(xs)>0
    return (1,b,c),sorted(xs)

def vectors(n,cap):
    def walk(left,prefix):
        if len(prefix)==n:
            if prefix and any(prefix) and next(v for v in prefix if v)>0:yield tuple(prefix)
            return
        for v in range(-left,left+1):yield from walk(left-abs(v),prefix+[v])
    return sorted(walk(cap,[]),key=lambda z:(sum(map(abs,z)),z))

def run(abc,xs,words):
    a,b,c=abc; L=a*b*c; H=a*b+a*c+b*c; J=a+b+c
    def point(x):
        squared=prod(1+t*x for t in abc);y=isqrt(squared)
        assert y*y==squared
        return (Q(x),Q(y))
    G=[point(x) for x in (0,*xs)]
    T=[None,*[(-Q(1,t),Q(0)) for t in abc]]
    def add(P,R):
        if P is None:return R
        if R is None:return P
        x,y=P;u,z=R
        if x==u and z==-y:return None
        m=(z-y)/(u-x) if x!=u else (3*L*x*x+2*H*x+J)/(2*y)
        r=(m*m-H)/L-x-u
        return r,m*(x-r)-y
    @cache
    def ordinary(vec):
        if not any(vec):return None
        i=next(i for i,z in enumerate(vec) if z)
        sign=1 if vec[i]>0 else -1
        before=list(vec);before[i]-=sign
        x,y=G[i]
        return add(ordinary(tuple(before)),(x,sign*y))
    found={};count=0
    for word in words:
        P=ordinary(word)
        for j,t in enumerate(T):
            group=add(P,t)
            if group is None:continue
            x,y=group;count+=1
            if x<=0 or x.denominator!=1:continue
            X=int(x)
            assert y.denominator==1 and y*y==prod(1+d*X for d in abc)
            found.setdefault(X,dict(x=X,y=int(abs(y)),word=word,torsion=j))
    assert set(xs)<=found.keys()
    return dict(abc=abc,known=xs,marks=[found[x] for x in sorted(found)],finite_abscissae_with_multiplicity=count)

if __name__=='__main__':
    p=ArgumentParser()
    p.add_argument('cap',type=int)
    p.add_argument('radius',type=int)
    p.add_argument('output',type=Path)
    args=p.parse_args()
    words=vectors(5,args.radius)
    hist=Counter()
    with gzip.open(args.output,'wt') as stream:
        for name,start in [('sadowski',2),('andrasek',3)]:
            for k in range(start,args.cap+1):
                abc,xs=family(name,k);s=run(abc,xs,words);s.update(family=name,k=k)
                stream.write(json.dumps(s,separators=(',',':'))+'\n')
                hist[len(s['marks'])]+=1
                if len(s['marks'])>=6:
                    args.output.with_name(f'six-{name}-{k}.json').write_text(json.dumps(s,indent=2)+'\n')
                    print('six distinct original square products',name,k,flush=True)
    print(json.dumps(dict(parameter_cap=args.cap,radius=args.radius,words=len(words),models=sum(hist.values()),histogram=dict(hist))))

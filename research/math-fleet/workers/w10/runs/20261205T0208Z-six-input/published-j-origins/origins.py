"""Exhaustive bounded least slopes on the j-invariants of the twelve published curves."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json
import sys
from sympy import factorint

HERE=Path(__file__).resolve().parent
BASE=HERE.parent
sys.path.insert(0,str(BASE/'fixed-j-origin'))
from search import previous
from marked_origins import sieve


@lru_cache(None)
def factor(n):
    v={int(p):int(e) for p,e in factorint(n).items()}
    assert prod(p**e for p,e in v.items())==n
    return v


def products(group):
    v=[1]
    for p,e in group:
        v=[u*p**i for i in range(e+1) for u in v]
    return v


def origins(B,C,a):
    D=C-B; stop=(C*a-1)//D
    if stop-a<=1000:
        for b in range(a+1,stop+1):
            c,v=divmod(B*a*b,C*a-D*b)
            if not v and gcd(a,gcd(b,c))==1:yield a,b,c
        return
    fs=Counter(factor(B*C))
    for p,e in factor(a).items():fs[p]+=2*e
    groups=[[],[]];size=[1,1]
    for p,e in sorted(fs.items(),key=lambda item:-item[1]):
        i=int(size[0]>size[1])
        groups[i].append((p,e));size[i]*=e+1
    left,right=map(products,groups)
    residues={}
    for v in left:
        if v>=B*a:continue
        g=gcd(v,D)
        if (C*a)%g:continue
        M=D//g
        if M not in residues:
            by=defaultdict(list)
            for w in right:by[w%M].append(w)
            residues[M]=by
        residue=(C*a//g)*pow(v//g,-1,M)%M
        for w in residues[M].get(residue,()):
            d=v*w
            if d>=B*a:continue
            b,t=divmod(C*a-d,D);assert t==0
            c,t=divmod(B*a*b,d)
            if not t and gcd(a,gcd(b,c))==1:yield a,b,c


def corpus():
    rows=json.loads((BASE/'published/table.json').read_bytes()); cfg={}
    for row in rows:
        a,b,c=row['abc'];r=Q(c*(b-a),b*(c-a))
        assert len(row['marks'])==5 and all(x>0 and y*y==prod(1+s*x for s in (a,b,c)) for x,y in row['marks'])
        for f in {r,1-r}:
            assert f not in cfg
            cfg[f]=(a,b,c)
    assert len(cfg)==24
    return cfg


def survey(H,X):
    marks=sieve(X); tally={}; rows=[]
    # The Campbell packet already covers this whole equality class at minimum<=2048.
    old={Q(104,125),Q(21,125)}
    cfg=corpus()
    with gzip.open(HERE/'origins.tsv.gz','wt',compresslevel=6) as fp:
        for r,source in sorted(cfg.items(),key=lambda kv:(-kv[1][-1],kv[0])):
            if r in old:continue
            B,C=r.as_integer_ratio(); stats=Counter()
            for a in range(1,H+1):
                for abc in origins(B,C,a):
                    a,b,c=abc
                    assert 0<a<b<c and Q(c*(b-a),b*(c-a))==r
                    hits=marks(abc)
                    stats[len(hits)]+=1
                    print(B,C,*abc,*hits,file=fp)
                    if hits: rows.append(dict(abc=abc,r=str(r),x=hits,source=source))
            tally[str(r)]=dict(stats)
    (HERE/'seeds.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    (HERE/'survey.json').write_text(json.dumps(dict(H=H,X=X,counts=tally,source_ratios={str(r):t for r,t in cfg.items()},inherited_shape=sorted(map(str,old))),indent=2)+'\n')


if __name__=='__main__': survey(int(sys.argv[1]),int(sys.argv[2]))

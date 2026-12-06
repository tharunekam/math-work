"""Exact physical Schur-complement certificates for additional invariant Vega16 chambers."""
import base64,json,lzma
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from pathlib import Path
from verify_invariant_orders import midpoint, polar, ORBITS, HERE

def neg_part_psd(h):
    a=[[F(v) if i==j or v<0 else F(0) for j,v in enumerate(row)] for i,row in enumerate(h)]
    c=len(a)
    for i in range(c):
        p=a[i][i]
        if p<0:return False
        if p==0:
            if any(a[i][j] for j in range(i+1,c)):return False
            continue
        for j in range(i+1,c):
            for k in range(j,c):
                v=a[j][k]-a[i][j]*a[i][k]/p
                a[j][k]=a[k][j]=v
    return True

def check(data):
    tested=0;leaves=0;splits=0;strict=0;gamma=None
    def go(corners,tree):
        nonlocal leaves,splits,tested
        if isinstance(tree[0],str):
            _,i,j,left,right=tree;assert 0<=i<7 and 0<=j<7 and i!=j
            m=midpoint(corners[i],corners[j]);l=corners.copy();r=corners.copy();l[j]=m;r[i]=m;splits+=1
            return min(go(l,left),go(r,right))
        assert len(tree)==7
        P=[tuple(v) for v in tree];D=[sum(c) for c in corners];f=[min(c) for c in corners]
        for k,(c,v) in enumerate(zip(corners,P)):
            assert len(v)==16 and all(type(a) is int and 0<=a<=2*b for a,b in zip(v,c)) and sum(v)==D[k]
        h=[[4*D[i]*D[j]-25*polar(P[i],P[j]) for j in range(7)] for i in range(7)]
        tested+=28;leaves+=1
        for g in (F(1,10),F(1,20),F(1,50),F(1,100),F(1,200),F(1,1000),F(1,10000),F(0)):
            a=[[h[i][j]-200*g*f[i]*f[j] for j in range(7)] for i in range(7)]
            if neg_part_psd(a):return g
        raise ValueError('negative exact Schur complement')
    certified=[]
    for i,p in enumerate(permutations(range(7))):
        if str(i) not in data:continue
        occupied=set();corners=[]
        for j in p:
            occupied.update(ORBITS[j]);corners.append(tuple(int(k in occupied) for k in range(16)))
        c=go(corners,data[str(i)]);certified.append(i)
        if c:
            strict+=1;gamma=c if gamma is None else min(gamma,c)
    assert len(certified)==len(data)
    return {'certified':len(data),'strict':strict,'least_strict_coefficient':str(gamma),'subsimplexes':leaves,'splits':splits,'quadratic_entries':tested}
if __name__=='__main__':
    path=HERE/'extra-invariant-psd.json.xz.b64'
    data=json.loads(lzma.decompress(base64.b64decode(path.read_bytes(),validate=True)))
    print(json.dumps(check(data),indent=2))

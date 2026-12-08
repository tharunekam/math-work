"""Compute the exact five two-descent coordinates of half-divisors and all torsion translates."""
import argparse,gzip,itertools,json,math,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from genus_two_intersections import sqrtq
from marked_census import read_census
from pade_exact import ev,monic,mul,plus
from transpose_search import Registry

def canonical(r):
    z=F(r);assert z;return z.numerator*z.denominator

def square(z):return z>=0 and math.isqrt(z)**2==z

def vectors(A):
    values=[(1,)*len(A[0])]
    for row in A:values += [tuple(a*b for a,b in zip(v,row)) for v in values]
    return values

def compose_shift(p,r):
    out=[]
    for a in reversed(p):out=plus(mul(out,[r,-1]),[a])
    return out

def half(r,cols):
    s=[sqrtq(r+c) for c in cols];a=monic([-z for z in s]);E=compose_shift(a[::2],r);U=compose_shift(a[1::2],r)
    f=monic([-z for z in cols]);assert plus(mul(E,E),mul([-r,1],mul(U,U)))==f and U[-1]==1 and len(U)==3
    delta=[]
    for j,c in enumerate(cols):
        z=math.prod(s[j]+b for k,b in enumerate(s) if k!=j);assert ev(U,-c)==z and z>0
        delta.append(canonical(z))
    return U,E,tuple(delta)

def torsion(cols):
    return [tuple(c-x if c!=x else math.prod(w-c for w in cols if w!=c) for c in cols) for x in cols]

def registry(paths):
    gs,_=read_census(paths[0]);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for path in paths[1:]:
        for z in json.loads(path.read_bytes()):add(reg,z,{})
    return reg.grids

def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--sources',type=Path,nargs='+',required=True);cli.add_argument('--out',type=Path,required=True);o=cli.parse_args();start=time.monotonic()
    grids=registry(o.sources);tors=[z for n in range(3) for z in itertools.combinations(range(5),n)];counts=Counter();hist=Counter();raw=sha256();live=[];branch=0
    for g in grids:
        C=[v*v for v in g['roots']];rows=sorted(g['known']);M=[half(r,C)[2] for r in rows];torsion_factors=torsion(C)
        D=vectors(M);T=[tuple(math.prod(torsion_factors[j][k] for j in subset) for k in range(5)) for subset in tors];allowed=[]
        for i,d in enumerate(D):
            for h,q in enumerate(T):
                if all(square(a*b) for a,b in zip(d,q)):allowed.append([i,h])
        assert [0,0] in allowed
        hist[len(allowed)]+=1;counts['eligible_cosets']+=len(allowed);counts['eligible_with_odd_coefficient']+=sum(bool(i) for i,h in allowed);counts['eligible_nonidentity_torsion']+=sum(not i and bool(h) for i,h in allowed)
        if len(allowed)>1:live.append([g['id'],allowed])
        raw.update((json.dumps([g['id'],allowed],separators=(',',':'))+'\n').encode());branch+=sum(-r in C for r in rows)
    out=dict(sources=[[q.name,sha256(q.read_bytes()).hexdigest()] for q in o.sources],charts=len(grids),halves=4*len(grids),marked_branch_rows=branch,tested_parity_torsion_cosets=256*len(grids),counts=counts,distribution=hist,torsion_subsets=tors,live=live,per_chart_sha256=raw.hexdigest(),seconds=time.monotonic()-start)
    o.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print({k:v for k,v in out.items() if k not in ('live','sources','torsion_subsets')});print('liftable charts',len(live))
if __name__=='__main__':main()

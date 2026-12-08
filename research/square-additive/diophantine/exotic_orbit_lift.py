"""Find reciprocal-orbit additive grids by a second concordant-forms elliptic extension on one right orbit."""
import argparse
import gzip,hashlib,json
import math,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from pathlib import Path
from asymmetric_report import certificate
from exotic_d1 import edge,root,h
from exotic_elliptic import plus
from transpose_search import rational_square

PRIMES=[31,37,41,43,47,53,59,61,67,71,73,79]

def residue(z,p):
    d=z.denominator%p
    return z.numerator%p*pow(d,-1,p)%p if d else p

def masks(orbits):
    filters=[]
    for p in PRIMES:
        sq={k*k%p for k in range(p)};mask=[0]*(p+1)
        for j,(u,v) in enumerate(orbits):
            U,V=residue(u,p),residue(v,p);bit=1<<j
            for x in range(p):
                if (U==p or (1+x*U)%p in sq) and (V==p or (1+x*V)%p in sq):mask[x]|=bit
            mask[p]|=bit
        filters.append(mask)
    return filters

def certify(A,B,x,u,v,t,w):
    X=[A,B,x,A*B/x];Y=[u,v,t,w]
    assert len(set(X))==len(set(Y))==4
    assert all(edge(a,b) for a in X for b in Y) and all(rational_square(z/A) for z in [*X,*Y])
    rr=[F(0),*[A/y for y in X]];cc=[F(0),*[A*y for y in Y]]
    return certificate(rr,cc)

def scan(A,B,right,upto,limit,left_seeds=()):
    lam=A*B
    right={v for v in right if v>0 and rational_square(v/A) and edge(A,v) and edge(B,v)}
    orbits=sorted({tuple(sorted((v,1/(lam*v)))) for v in right if lam*v*v!=1})
    assert all(u!=v and all(edge(t,w) for t in [A,B] for w in [u,v]) for u,v in orbits)
    fs=masks(orbits);count=Counter(); seen=set();witnesses=[]
    for j,(u,v) in enumerate(orbits):
        r2=v/u;c2=1+r2;c1=r2
        points=[]
        for init in [A,*[z for z in left_seeds if z not in (A,B) and edge(z,u) and edge(z,v)]]:
            X=1/(u*init);Y=root(X)*root(X+1)*root(X+r2)
            assert Y*Y==X*(X+1)*(X+r2)
            points.append((X,Y))
        candidates=[]
        for P in points:
            Q=None
            for k in range(1,upto+1):
                Q=plus(Q,P,c2,c1);candidates.append(Q)
        for i,P in enumerate(points):
            for Q in points[i+1:]:
                candidates.extend([plus(P,Q,c2,c1),plus(P,(Q[0],-Q[1]),c2,c1)])
        for Q in candidates:
            if Q is None or Q[0]<=0:continue
            count['elliptic_points']+=1
            x=1/(u*Q[0])
            if h(x)>limit:continue
            x=min(x,lam/x)
            if x in [A,B] or x*x==lam or x in seen:continue
            seen.add(x)
            assert rational_square(x/A) and edge(x,u) and edge(x,v)
            assert edge(lam/x,u) and edge(lam/x,v)
            count['distinct_new_left_orbits']+=1
            active=(1<<len(orbits))-1
            for prime,mask in zip(PRIMES,fs,strict=True):
                active&=mask[residue(x,prime)]
            assert active&(1<<j)
            active^=1<<j
            while active:
                ix=(active&-active).bit_length()-1;active&=active-1
                t,w=orbits[ix];count['surviving_second_orbits']+=1
                if edge(x,t) and edge(x,w):
                    proof=certify(A,B,x,u,v,t,w);witnesses.append(proof);print('FIVE',json.dumps(proof),flush=True)
    return dict(right_orbits=len(orbits),**count),witnesses

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pairs',type=Path,required=True);p.add_argument('--elliptic',type=Path)
    p.add_argument('--multiple',type=int,required=True);p.add_argument('--right-bits',type=int,required=True)
    p.add_argument('--left-bits',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--seed-neighbours',action='store_true')
    a=p.parse_args();data=json.loads(a.pairs.read_bytes())['pair_records'];all_extra=defaultdict(set)
    if a.elliptic:
        f=gzip.open(a.elliptic,'rt') if a.elliptic.suffix=='.gz' else a.elliptic.open()
        with f:
            for line in f:
                i,j,v=line.split();x=F(v)
                if h(x)<=a.right_bits:all_extra[int(i)].add(x)
    info=[];witnesses=[];start=time.monotonic()
    for row in data:
        i=row['pair_index'];A,B=map(F,row['pair']);initial=set(map(F,row['extra_common_squareclass_values']))
        candidates=initial|all_extra[i]|{A,B}
        stats,yes=scan(A,B,candidates,a.multiple,a.left_bits,initial if a.seed_neighbours else ())
        info.append(dict(pair=i,**stats));witnesses+=yes
        if witnesses:break
    out=dict(inputs_sha256=hashlib.sha256(a.pairs.read_bytes()).hexdigest(),right_height_bits=a.right_bits,
             left_height_bits=a.left_bits,multiple=a.multiple,seed_neighbours=a.seed_neighbours,
             pairs=info,seconds=time.monotonic()-start,witnesses=witnesses)
    a.out.write_text(json.dumps(out,indent=2)+'\n')
    print('orbits',sum(q['right_orbits'] for q in info),'new left',sum(q.get('distinct_new_left_orbits',0) for q in info),'five',len(witnesses))

if __name__=='__main__':main()

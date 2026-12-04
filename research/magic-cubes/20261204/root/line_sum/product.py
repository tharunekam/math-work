"""At a fixed row of sum 1, choose two bounded elliptic columns; leave the third unrestricted."""
from pathlib import Path
from fractions import Fraction as F
from collections import deque
from itertools import product
import argparse,json,sys
import numpy as np
from sympy import primerange
from sympy.external.gmpy import iroot
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify_cube_witness import verify
where=Path(__file__).resolve().parent
groups=json.loads((where/'selected_groups.json').read_text())
row=[F(g['axis']) for g in groups]
assert sum(a**3 for a in row)==1
def add(P,Q,p=None):
    if P is None:return Q
    if Q is None:return P
    x,y=P;a,b=Q
    if x==a and ((y+b)%p==0 if p else y==-b):return None
    n,d=(3*x*x,2*y) if P==Q else (b-y,a-x)
    s=n*pow(d,-1,p)%p if p else n/d
    z=s*s-x-a
    if p:z%=p
    t=s*(x-z)-y
    return z,t%p if p else t
def neg(P,p):
    return None if P is None else (P[0],(-P[1])%p if p else -P[1])
def raw_group(id,p):
    g=groups[id];G=[tuple(map(F,pt)) for pt in g['basis_candidates']]
    if p:G=[tuple(v.numerator*pow(v.denominator,-1,p)%p for v in pt) for pt in G]
    return G
def all_points(G,p):
    Q=deque([None]);seen={None}
    while Q:
        a=Q.popleft()
        for b in G:
            c=add(a,b,p)
            if c not in seen:seen.add(c);Q.append(c)
    return seen
def box_points(G,B,p):
    pts=[None]
    for gen in G:
        pos=[None]
        for i in range(B):pos.append(add(pos[-1],gen,p))
        mult=[neg(z,p) for z in pos[:0:-1]]+pos
        pts=[add(x,y,p) for x in pts for y in mult]
    return pts
def exact_at(G,v):
    S=None
    for P,n in zip(G,v):
        if n<0:P=neg(P,None);n=-n
        while n:
            if n%2:S=add(S,P)
            n//=2
            if n:P=add(P,P)
    return S
def pair(id,P,p=None):
    if P is None or P[0]==0:return None
    x,y=P;d=groups[id]['d'];s=F(groups[id]['scale'])
    if p:
        w=s.numerator*pow(s.denominator*6*x,-1,p)%p
        return (w*(36*d+y))%p,(w*(36*d-y))%p
    return s*(36*d+y)/(6*x),s*(36*d-y)/(6*x)
def cube_root(x):
    if x<=0:return None
    a,c=iroot(x.numerator,3);b,d=iroot(x.denominator,3)
    return F(int(a),int(b)) if c and d else None
def solve(i,j,bi,bj,lim):
    k=3-i-j
    def indices(idx,b):
        r=groups[idx]['rank'];vs=list(product(range(-b,b+1),repeat=r))
        keep=np.array([bool(sum(abs(x) for x in v)) and (abs(v[0])!=1 or any(v[1:])) for v in vs])
        return [v for v,a in zip(vs,keep) if a],keep
    vi,ki=indices(i,bi);vj,kj=indices(j,bj);n1=len(vi);n2=len(vj)
    primes=[];data=[];ctl=0
    for p0 in primerange(13,2000):
        p=int(p0)
        if p%3!=1 or any(g['d']%p==0 or F(g['scale']).denominator%p==0 or any(F(v).denominator%p==0 for pt in g['basis_candidates'] for v in pt) for g in groups):continue
        G=[raw_group(a,p) for a in range(3)]
        def values(id,pts):
            return np.fromiter((p if (r:=pair(id,z,p)) is None else pow(r[0],3,p) for z in pts),dtype=np.int32,count=len(pts))
        I=values(i,box_points(G[i],bi,p))[ki];J=values(j,box_points(G[j],bj,p))[kj]
        local=all_points(G[k],p);admit=np.zeros(p,dtype=np.bool_)
        for z in local:
            r=pair(k,z,p)
            if r is not None:admit[pow(r[0],3,p)]=True
        # Planted cyclic Latin completions use the original row's three coordinates.
        orig=[v.numerator*pow(v.denominator,-1,p)%p for v in row]
        for sign in (1,-1):
            z=(1-pow(orig[(i+sign)%3],3,p)-pow(orig[(j+sign)%3],3,p))%p
            assert z==pow(orig[(k+sign)%3],3,p) and admit[z];ctl+=1
        res=np.arange(p+1,dtype=np.int32)
        ok=admit[(1-res[:,None]-J[None,:])%p]
        ok[:,J==p]=True;ok[p,:]=True
        masks=np.packbits(ok,axis=1,bitorder='little');data.append((I,masks))
        primes.append(p)
        if len(primes)>=lim:break
    hits=[]
    for start in range(0,n1,96):
        vals=None
        for I,masks in data:
            a=masks[I[start:start+96]]
            if vals is None:vals=a.copy()
            else:np.bitwise_and(vals,a,out=vals)
            if not np.any(vals):break
        for u,w in zip(*np.nonzero(np.unpackbits(vals,axis=1,count=n2,bitorder='little'))):
            hits.append((vi[start+int(u)],vj[int(w)]))
    complete=[];reason={};details=[]
    for v,w in hits:
        pp=pair(i,exact_at(raw_group(i,None),v));qq=pair(j,exact_at(raw_group(j,None),w))
        item={'coefficients':[list(v),list(w)]}
        if pp is not None and qq is not None:
            rad=[1-pp[t]**3-qq[t]**3 for t in range(2)]
            signed=[(0 if z==0 else (None if (t:=cube_root(abs(z))) is None else (t if z>0 else -t))) for z in rad]
            item.update(first_two_columns=[[str(z) for z in q] for q in (pp,qq)],remaining_radicands=[str(z) for z in rad],signed_remaining_roots=[None if z is None else str(z) for z in signed])
            if None not in signed:
                cols={i:pp,j:qq,k:signed};signed_grid=[row]+[[cols[h][t] for h in range(3)] for t in range(2)]
                assert all(sum(z**3 for z in ar)==1 for ar in signed_grid) and all(sum(signed_grid[a][b]**3 for a in range(3))==1 for b in range(3))
                item['signed_grid']=[[str(z) for z in ar] for ar in signed_grid];item['globally_distinct']=len({z for ar in signed_grid for z in ar})==9
        if pp is None or qq is None:why='not finite'
        elif min(*pp,*qq)<=0:why='not positive'
        else:
            R=tuple(cube_root(1-pp[t]**3-qq[t]**3) for t in range(2))
            if any(u is None for u in R):why='not two positive cubes'
            else:
                cols={i:pp,j:qq,k:R};ar=[row]+[[cols[h][t] for h in range(3)] for t in range(2)]
                if len({z for tr in ar for z in tr})!=9:why='repeated cell'
                else:
                    inp={'kind':'semimagic_roots','roots':[[str(a) for a in rr] for rr in ar]};complete.append({'input':inp,'verified':verify(inp)});why='verified full square'
        reason[why]=reason.get(why,0)+1;item['outcome']=why;details.append(item)
    return {'two_bounded_axes':[i,j],'full_ranks':[groups[i]['rank'],groups[j]['rank']],
            'coefficient_bounds':[bi,bj],'noncontrol_vector_counts':[n1,n2],
            'pairs_tested':n1*n2,'unbounded_axis':k,'unbounded_axis_rank':groups[k]['rank'],
            'good_primes':primes,'Latin_reduction_controls':ctl,'exact_survivors':len(hits),
            'exact_reasons':reason,'exact_survivor_details':details,'complete_witnesses':complete}
if __name__=='__main__':
    pa=argparse.ArgumentParser();pa.add_argument('i',type=int);pa.add_argument('j',type=int);pa.add_argument('b',type=int);pa.add_argument('c',type=int);pa.add_argument('lim',type=int);v=pa.parse_args()
    out=solve(v.i,v.j,v.b,v.c,v.lim);s=json.dumps(out,indent=2)+'\n'
    (where/f'product_{v.i}{v.j}_{v.b}_{v.c}.json').write_text(s);print(s)

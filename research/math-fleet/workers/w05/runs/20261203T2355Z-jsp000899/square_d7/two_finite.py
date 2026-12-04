"""Conservative interval check of every real zero-dimensional branch of two spectra."""
from functools import lru_cache
from itertools import combinations,product
from collections import Counter
from pathlib import Path
import json,sys
import sympy as s
from mpmath import iv
from two_parameters import setup,vars
iv.dps=50

def pi(r):
    q=s.Rational(r);return iv.mpf(int(q.p))/int(q.q)
def closed(lo,hi):return iv.mpf([lo.a,hi.b])
def intersects(a,b):return not(a.b<b.a or b.b<a.a)
@lru_cache(None)
def terms(p,Z):
    return [(e,pi(c)) for e,c in s.Poly(p,*Z).terms()]
def ev(p,Z,at):
    v=iv.mpf(0)
    for e,c in terms(p,Z):
        a=c
        for k,n in enumerate(e):
            if n:a=a*at[k]**n
        v+=a
    return v
@lru_cache(None)
def zeros(gs,n):
    z=vars[:n];G=tuple(s.sympify(g) for g in gs);roots=[]
    for j,v in enumerate(z):
        order=[u for u in z if u!=v]+[v]
        g=s.groebner(G,*order,domain=s.QQ,order='lex')
        f=next(p.as_expr() for p in g.polys if not(p.as_expr().free_symbols-{v}))
        p=s.Poly(f,v,domain=s.QQ).sqf_part()
        rr=[closed(pi(a),pi(b)) for (a,b),m in p.intervals(eps=s.Rational(1,10**22))]
        roots.append(rr)
    return tuple(root for root in product(*roots) if all(intersects(ev(g,z,root),iv.mpf(0)) for g in G))

def d(p,q):return (p[0]-q[0])**2+(p[1]-q[1])**2
def orbit(p):
    x,y=p
    return [(h*a,k*b) for a,b in ((x,y),(y,x)) for h,k in ((1,1),(1,-1),(-1,1),(-1,-1))]
def qpoint(t,V):
    a,b,c,d=t;return ((V[d]-V[a])/4,(V[c]-V[b])/4)
def star_size4(U,V,extra=None):
    # Only presence in the proposed palette is required. Omitting no-three-collinear checks can only retain extras.
    old=tuple(V)+(tuple() if extra is None else (extra,))
    nb=[[any(intersects(d(a,b),v) for v in old) for b in U] for a in U]
    return [t for t in combinations(range(len(U)),4) if all(nb[i][j] for i,j in combinations(t,2))]
def complete_m7(V,S):
    # Both four-site orbit subsets have no requirement on orientation a priori.
    U,W=map(lambda p:orbit(qpoint(p,V)),S)
    aa,bb=star_size4(U,V),star_size4(W,V)
    if not aa or not bb:return 'no_internal_fours'
    cross=[[any(intersects(d(x,y),v) for v in V) for y in W] for x in U]
    pairs=[(a,b) for a in aa for b in bb if all(cross[i][j] for i in a for j in b)]
    if not pairs:return 'no_cross_fours'
    axis=[]
    for i,j in combinations(range(len(V)),2):
        low,high=V[i],V[j]
        if intersects((high-low)**2,4*(low+high-2)):
            a=(high-low)/4;axis.extend([(h*a,k*a) for h,k in [(1,1),(-1,-1),(1,-1),(-1,1)]])
    if len(axis)<4:return 'fewer_four_axial'
    at=star_size4(axis,V)
    if not at:return 'no_axial_four'
    au=[[any(intersects(d(x,y),v) for v in V) for y in U] for x in axis]
    aw=[[any(intersects(d(x,y),v) for v in V) for y in W] for x in axis]
    for ax in at:
        for aa,bb in pairs:
            if all(au[i][j] for i in ax for j in aa) and all(aw[i][j] for i in ax for j in bb):return 'unresolved'
    return 'no_simultaneous_16'
def intersect_one(candidate,unmatched):
    # The seven-length budget leaves at most one common value outside known six.
    out=candidate
    for z in unmatched:
        if out is None:out=z
        else:
            if not intersects(out,z):return False,None
            out=iv.mpf([max(out.a,z.a),min(out.b,z.b)])
    return True,out
def complete_m6(V,S):
    U,W=map(lambda p:orbit(qpoint(p,V)),S)
    def unmatched(v):return None if any(intersects(v,x) for x in V) else v
    def sub_four(U):
        Q=[[unmatched(d(p,q)) for q in U] for p in U]
        ans=[]
        for t in combinations(range(8),4):
            ok,ex=intersect_one(None,(Q[i][j] for i,j in combinations(t,2) if Q[i][j] is not None))
            if ok:ans.append((t,ex))
        return ans
    A,B=sub_four(U),sub_four(W)
    if not A or not B:return 'no_internal_fours'
    cross=[[unmatched(d(p,q)) for q in W] for p in U];pairs=[]
    for a,x in A:
        for b,y in B:
            ok,e=intersect_one(x,[v for v in [y]+[cross[i][j] for i in a for j in b] if v is not None])
            if ok:pairs.append((a,b,e))
    if not pairs:return 'no_cross_fours'
    if all(e is not None for _,_,e in pairs):
        # A genuine extension induces a 7-value palette contained in V plus one of these intervals.
        seen=set()
        for a,b,e in pairs:
            key=(str(e.a),str(e.b))
            if key in seen:continue
            seen.add(key)
            # The six known indices/S are retained; the appended exceptional interval has no prescribed order.
            Uq,Wq=U,W;palette=tuple(V)+(e,)
            axis=[]
            for h,k in combinations(range(7),2):
                u,v=palette[h],palette[k]
                if intersects((v-u)**2,4*(u+v-2)):
                    f=(v-u)/4;axis.extend([(x*f,y*f) for x,y in [(1,1),(-1,-1),(1,-1),(-1,1)]])
            if len(axis)>=4 and star_size4(axis,palette):return 'unresolved_m6_axial'
        return 'no_axial_four'
    return 'unresolved_m6_free_extra'

def main(path):
    stats=Counter();pending=[]
    for row in map(json.loads,open(path)):
        if not any(b['dim']=='finite' for b in row['branches']):continue
        L,Z,eq,S=setup(row['input']);m=len(L)
        for b in row['branches']:
            if b['dim']!='finite':continue
            for ordinal,r in enumerate(zeros(tuple(b['G']),len(Z))):
                V=tuple(ev(z,Z,r) for z in L)
                if V[0].b<=0 or any(v.b<=u.a for u,v in zip(V,V[1:])):continue
                if any(not intersects(ev(f,Z,r),iv.mpf(0)) for f in eq):continue
                result=complete_m7(V,S) if m==7 else complete_m6(V,S)
                stats[str(m)+':'+result]+=1
                if result.startswith('unresolved'):pending.append({'row':row['input'],'G':b['G'],'root_enclosure_index':ordinal,'reason':result})
    print(json.dumps({'stats':dict(stats),'pending':pending},indent=2))
if __name__=='__main__':main(sys.argv[1])

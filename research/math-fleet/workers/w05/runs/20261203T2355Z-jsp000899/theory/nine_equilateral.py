"""All three equilateral residue classes in the low-witness nine-site reduction."""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def distinct_polys(items):
    return list({tuple(sorted(f.items())):f for f in items}.values())
import json
import sympy as S
import two_eisenstein_blocks as K
from nine_rigid_pairs import generic
from hexagon_five_extensions import valid,distance,diff,norm
from hexagon_five_budget_five import roots
from extend_finite_five_four import witness

TRI=[(2,0),(-1,1),(-1,-1)]
def sym(p):
    return sum(a*K.z**i for i,a in enumerate(p))
def orientation():
    special,families=generic(TRI,TRI,6)
    forms=set()
    for kind,point in families:
        assert kind=='two'
        x,y,d=map(sym,point)
        forms.add(S.factor((x*x+3*y*y)/(d*d)))
    return sorted(map(str,forms)),sorted(map(str,special))

# Integer polynomials in q, wrapped in Sympy's efficiently cached ring.
from sympy.polys import ring, ZZ
P,q=ring('q',ZZ)
def det(u,v):return u[0]*v[1]-u[1]*v[0]
def dotnorm(u):return u[0]*u[0]+3*u[1]*u[1]
def subtract(u,v):return [a-b for a,b in zip(u,v)]
def xysolve(seed,idx,vals):
    i,j,k=idx
    a,b,c=[seed[s] for s in idx]
    eq1=[2*(b[0]-a[0]),6*(b[1]-a[1])]
    eq2=[2*(c[0]-a[0]),6*(c[1]-a[1])]
    d=det(eq1,eq2)
    r1=dotnorm(b)-dotnorm(a)+vals[0]-vals[1]
    r2=dotnorm(c)-dotnorm(a)+vals[0]-vals[2]
    return r1*eq2[1]-eq1[1]*r2,eq1[0]*r2-r1*eq2[0],d
@lru_cache(None)
def qroots(p):
    if not p:return set()
    return {F(n) for n in S.Poly(p.as_expr(),q.as_expr()).ground_roots()}
def pcross(u,v):return [u[i]*v[j]-u[j]*v[i] for i,j in ((1,2),(2,0),(0,1))]
def canon(p):
    v=next(f for f in p if f)
    common=v
    for f in p:common=common.gcd(f)
    pp=tuple(f.exquo(common) for f in p)
    return tuple(-f for f in pp) if pp[2].LC<0 else pp
def root_tests():
    seed=[(P(x),P(y)) for x,y in TRI]+[(P(x)+q,P(y)) for x,y in TRI]
    old=[q*q,q*q+12,q*q+12-6*q,q*q+12+6*q]
    exceptions={F(2)};families=set();considered=set()
    def test(pt):
        if pt in considered:return
        considered.add(pt)
        X,Y,D=pt
        spokes=[dotnorm([X-D*x,Y-D*y]) for x,y in seed]
        forms=distinct_polys([k*D*D for k in old]+spokes)
        if len(forms)>5:
            for f,g in combinations(forms[:6],2):exceptions.update(qroots(f-g))
            return
        for a,b in combinations(seed,2):
            if not det(subtract(a,b),(X-D*a[0],Y-D*a[1])):return
        families.add(pt)
    for ix in combinations(range(6),3):
        # At least three known hits, or at least four hits on the single new circle.
        pt=xysolve(seed,ix,[P.zero]*3)
        if not pt[2]:continue
        exceptions.update(qroots(pt[2]))
        test(canon(pt))
        for vv in product(old,repeat=3):
            X,Y,D=xysolve(seed,ix,vv);a=seed[ix[0]]
            poly=dotnorm([X-D*a[0],Y-D*a[1]])-vv[0]*D*D
            if poly:exceptions.update(qroots(poly))
            else:test(canon((X,Y,D)))
    pts=sorted({tuple(str(v) for v in p):p for p in families}.values(),key=str)
    generic_triplets=[]
    for i,j,k in combinations(range(len(pts)),3):
        triple=[pts[h] for h in (i,j,k)]
        polys=[]
        for (x,y,d),(a,b,c) in combinations(triple,2):
            polys.append(dotnorm([x*c-a*d,y*c-b*d])-12*(d*c)**2)
        nonzero=[p for p in polys if p]
        if nonzero:
            exceptions.update(qroots(min(nonzero,key=lambda f:f.degree())))
            continue
        D=pts[i][2]*pts[j][2]*pts[k][2]
        union=[v*D*D for v in old]
        for X,Y,d in triple:
            c=D.exquo(d)
            union.extend(dotnorm([c*(X-a*d),c*(Y-b*d)]) for a,b in seed)
        keys=distinct_polys(union)
        if len(keys)>5:
            for f,g in combinations(keys[:6],2):exceptions.update(qroots(f-g))
        else:
            full=[(a*D,b*D) for a,b in seed]+[(x*D.exquo(d),y*D.exquo(d)) for x,y,d in triple]
            # Identities over Q(q) persist at every admissible nonpole parameter.
            # Comparing coefficient dictionaries has no dependence on interned symbols.
            W0=0
            for center in full:
                bins=Counter(str(dotnorm(subtract(center,a))) for a in full if a is not center)
                W0+=sum(v*(v-1)//2 for v in bins.values())
            generic_triplets.append({'indices':[i,j,k],'W_identity_lower_bound':W0})
    return sorted(qv for qv in exceptions if qv>0),pts,generic_triplets,len(considered)
def fixed(qv):
    seed=[(F(x),F(y)) for x,y in TRI]+[(F(x)+qv,F(y)) for x,y in TRI]
    if not valid(seed):return {}
    old={distance(a,b) for a in seed[:3] for b in seed[3:]}
    if min(v3(o) for o in old)!=max(v3(o) for o in old) or max(v3(o) for o in old)>=1:return {}
    cand=set()
    # With three or more hits at previously unknown labels, they form a
    # circumcenter unless all new labels have at most two hits. With ≤2
    # available new labels this other case leaves at least two known hits.
    for a,b,c in combinations(seed,3):
        eq1=(2*(b[0]-a[0]),6*(b[1]-a[1]));eq2=(2*(c[0]-a[0]),6*(c[1]-a[1]))
        d=det(eq1,eq2);r1=norm(b)-norm(a);r2=norm(c)-norm(a)
        cand.add(((r1*eq2[1]-eq1[1]*r2)/d,(eq1[0]*r2-r1*eq2[0])/d))
    for a,b in combinations(seed,2):
        dx,dy=diff(b,a);s=norm((dx,dy))
        for k,l in product(old,repeat=2):
            t=(s+k-l)/(2*s)
            for z in roots((k/s-t*t)/3):
                cand.add((a[0]+t*dx-3*z*dy,a[1]+t*dy+z*dx))
    cand={p for p in cand if valid(seed+[p]) and all(v3(distance(p,a))==v3(next(iter(old))) for a in seed)
          and len(old|{distance(p,a) for a in seed})<=5}
    found=[]
    for a,b,c in combinations(sorted(cand),3):
        if {distance(a,b),distance(b,c),distance(c,a)}!={12}:continue
        sites=seed+[a,b,c]
        if not valid(sites):continue
        if len(old|{distance(x,y) for x in (a,b,c) for y in seed})<=5:
            found.append({'third':[[str(x),str(y)] for x,y in (a,b,c)],'W':witness(sites)})
    return {'points':len(cand),'triples':found}
def v3(n):
    if not n:raise ValueError
    a,b=n.numerator,n.denominator;r=0
    while a%3==0:a//=3;r+=1
    while b%3==0:b//=3;r-=1
    return r
if __name__=='__main__':
    forms,special=orientation()
    events,pts,open_,examined=root_tests()
    print(json.dumps({'center_norms':forms,'orientation_events':special,'shift_events':list(map(str,events)),
           'generic_locations_tested':examined,'generic_single_sites':[[str(u) for u in p] for p in pts],
           'generic_triplets':open_,'fixed_shifts':{str(v):fixed(v) for v in events}},sort_keys=True))

"""Four-plus-three near-rigid nested Eisenstein residue blocks at cross budget four."""
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
import json
import two_eisenstein_blocks as K
from hexagon_five_extensions import valid,norm,diff,distance,palette
from nine_hex_components import vthree
from hexagon_five_budget_five import roots
from extend_finite_five_four import witness

TRI=[('small_equilateral',[(0,0),(2,0),(1,1)]),
     ('large_equilateral',[(2,0),(-1,1),(-1,-1)]),
     ('obtuse',[(0,0),(2,0),(-1,1)])]
def generic(A,B,num):
    fs=K.affines(A,B);forb=K.forbidden(A,B);exc=set();un=[]
    for f,g in combinations(fs[:num],2):
        h=K.minus(f,g)
        exc.update(K.ratroots(next(p for p in h if p)))
        if any(not any(K.cross(h,v)) for v in forb):continue
        reps=K.distinct_reps(fs,lambda v:K.cross(h,v),num)
        if len(reps)<num:un.append(['one',h]);continue
        for m,n in combinations(reps,2):
            W=K.cross(h,K.minus(m,n))
            exc.update(K.ratroots(W[2] or next(p for p in W if p)))
            if not W[2] or any(not K.dot(W,v) for v in forb):continue
            vs=list(dict.fromkeys(K.dot(W,v) for v in fs))
            if len(vs)<num:un.append(['two',W]);continue
            for a,b in combinations(vs[:num],2):exc.update(K.ratroots(K.sub(a,b)))
    return exc,un
def fixed(A,B,t,num):
    U=((1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t)) if t is not None else (F(-1),F(0))
    b=[(U[0]*x-3*U[1]*y,U[1]*x+U[0]*y) for x,y in B]
    fs=[(2*(v[0]-a[0]),6*(v[1]-a[1]),norm(diff(a,v))) for a in A for v in b]
    banned=set()
    for P,Q,s in ((A,b,1),(b,A,-1)):
        for a,c in combinations(P,2):
            dx,dy=diff(c,a)
            for q in Q:banned.add(K.normalizeQ((-s*F(dy),s*F(dx),dx*(q[1]-a[1])-dy*(q[0]-a[0]))))
    first=list(dict.fromkeys(fs))[:num];un=[];points=set();actual={}
    if len(first)<num:return actual,['plane']
    for f,g in combinations(first,2):
        h=K.normalizeQ(K.subtractQ(f,g))
        if h in banned or h[:2]==(0,0):continue
        reps=K.distinct_reps(fs,lambda v:K.crossQ(v,h),num)
        if len(reps)<num:un.append(str(h));continue
        for v,w in combinations(reps,2):
            d=K.crossQ(h,K.subtractQ(v,w))
            if d[2]:points.add((d[0]/d[2],d[1]/d[2]))
    for p in points:
        V=[(a+p[0],c+p[1]) for a,c in b]
        if not valid(A+V):continue
        ds={distance(a,v) for a in A for v in V}
        if len(ds)>=num or max(map(vthree,ds))>=0:continue
        actual[tuple(sorted(V))]=ds
    return actual,un
def sweep(name1,A,name2,B):
    exc,un=generic(A,B,5);special=[];found={}
    for t in sorted(exc)+[None]:
        d,u=fixed(A,B,t,5);found.update(d)
        if u:special.append([str(t),u])
    return {'seeds':[name1,name2],'orientations':len(exc)+1,'generic_open':un,'special_open':special,
            'pairs':[[[[str(x),str(y)] for x,y in b],list(map(str,sorted(ds)))] for b,ds in found.items()]}
if __name__=='__main__':
    for an,A in [('rhombus',K.RH),('triangle_center',K.TR)]:
        for bn,B in TRI:print(json.dumps(sweep(an,A,bn,B),sort_keys=True),flush=True)

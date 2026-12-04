"""All-five-subsets-five-colors branch of an eight-site Eisenstein five-distance set."""
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
import json
import two_eisenstein_blocks as K
from hexagon_five_extensions import valid,palette,norm,diff
from hexagon_five_budget_five import roots
from extend_finite_five_four import witness

A=[(0,0),(2,0),(1,1)]

def viable(vals):
    # vals are the nine A--B distances, or their equivalence classes.
    if len(set(vals))!=4:return False
    for removed in range(3):
        if len({v for i,v in enumerate(vals) if i//3!=removed})!=4:return False
        if len({v for i,v in enumerate(vals) if i%3!=removed})!=4:return False
    return True

def generic():
    fs=K.affines(A,A);forb=K.forbidden(A,A);exceptions=set();open_= [];counts=Counter()
    for f,g in combinations(fs[:5],2):
        h=K.minus(f,g)
        exceptions.update(K.ratroots(next(p for p in h if p)))
        if any(not any(K.cross(h,v)) for v in forb):continue
        reps=K.distinct_reps(fs,lambda v:K.cross(h,v),5)
        if len(reps)<5:
            if viable([K.cross(h,v) for v in fs]):open_.append(['one',h])
            else:counts['one_failed_color']+=1
            continue
        for m,n in combinations(reps,2):
            W=K.cross(h,K.minus(m,n))
            exceptions.update(K.ratroots(W[2] or next(p for p in W if p)))
            if not W[2] or any(not K.dot(W,v) for v in forb):continue
            vals=[K.dot(W,v) for v in fs]
            unique=list(dict.fromkeys(vals))
            if len(unique)<5:
                if viable(vals):open_.append(['two',W])
                else:counts['two_failed_color']+=1
                continue
            for a,b in combinations(unique[:5],2):exceptions.update(K.ratroots(K.sub(a,b)))
    return exceptions,open_,counts

def specialized(t):
    U=((1-3*t*t)/(1+3*t*t),2*t/(1+3*t*t)) if t is not None else (F(-1),F(0))
    B=[(U[0]*x-3*U[1]*y,U[1]*x+U[0]*y) for x,y in A]
    forms=[(2*(p[0]-a[0]),6*(p[1]-a[1]),norm(diff(a,p))) for a in A for p in B]
    banned=set()
    for fixed,moving,sign in [(A,B,1),(B,A,-1)]:
        for a,b in combinations(fixed,2):
            dx,dy=diff(b,a)
            for c in moving:banned.add(K.normalizeQ((-sign*F(dy),sign*F(dx),dx*(c[1]-a[1])-dy*(c[0]-a[0]))))
    unique=list(dict.fromkeys(forms));open_=[];points=set()
    if len(unique)<5:
        if viable(forms):open_.append('entire_plane')
        return {},open_
    for f,g in combinations(unique[:5],2):
        h=K.normalizeQ(K.subtractQ(f,g))
        if h in banned or h[:2]==(0,0):continue
        vals=[K.crossQ(h,v) for v in forms]
        rr=K.distinct_reps(forms,lambda v:K.crossQ(h,v),5)
        if len(rr)<5:
            if viable(vals):open_.append(str(h))
            continue
        for a,b in combinations(rr,2):
            W=K.crossQ(h,K.subtractQ(a,b))
            if W[2]:points.add((W[0]/W[2],W[1]/W[2]))
    hits={}
    for c in points:
        moved=[(x+c[0],y+c[1]) for x,y in B]
        if not valid(A+moved):continue
        ds=[norm(diff(a,b)) for a in A for b in moved]
        if 4 in ds or not viable(ds):continue
        hits[tuple(sorted(moved))]=set(ds)
    return hits,open_

def finish(b,old):
    V=A+list(b);x,y=diff(A[1],A[0]);q=norm((x,y));Q=set()
    # Fix the two centers to distinct vertices of A. The C sites have only
    # the already known four cross lengths to both of them.
    for a in old:
        for v in old:
            s=(q+a-v)/(2*q)
            for r in roots((a/q-s*s)/3):
                p=(A[0][0]+s*x-3*r*y,A[0][1]+s*y+r*x)
                if valid(V+[p]) and all(norm(diff(p,a)) in old for a in V):Q.add(p)
    hits=[]
    for a,c in combinations(sorted(Q),2):
        P=V+[a,c]
        if norm(diff(a,c))!=4 or not valid(P):continue
        if any(len(palette(ss))<5 for ss in combinations(P,5)):continue
        hits.append((witness(P),P))
    return hits

def main():
    exc,un,stats=generic()
    row=[];placements={}
    for t in sorted(exc)+[None]:
        got,unc=specialized(t)
        if unc:row.append((str(t),unc))
        placements.update(got)
    final=[(w,[list(map(str,p)) for p in V]) for b,old in placements.items() for w,V in finish(b,old)]
    print(json.dumps({'finite_orientations':len(exc)+1,'generic_open':un,'generic_counts':dict(stats),'special_open':row,'triangle_pair_placements':len(placements),'full_eight_site_placements':final},sort_keys=True))
if __name__=='__main__':main()

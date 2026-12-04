"""Finite two-collision search for arbitrary complex scale-and-rotation t.

For a budget s every set of s+1 profiles forces a collision. After fixing its
normal h, another s+1 distinct classes mod h forces an independent collision.
"""
from itertools import combinations, product
from collections import Counter
import json
from mixed_square_templates import normalize,wedge,coset,squared_profile,PAIRS,TRIPLES


BASE=[(5,0),(0,5),(-5,0),(0,-5),(3,3),(3,-3),(-3,3),(-3,-3)]
TRIANGLE=[(0,0),(1,0),(0,1)]
SQUARE=TRIANGLE+[(1,1)]
SCALENE=[(0,0),(1,0),(2,3)]

def difference(p,q):return tuple(a-b for a,b in zip(p,q))

def coefficients(A,B):
    sites=[a+b for a in A for b in B]
    return sorted({squared_profile(*difference(p,q)) for p,q in combinations(sites,2)})

def fast_key(form, W):
    a,b,c,d=form;u,v,w,x,y,z=W
    return (u*c-v*b+x*a,u*d-w*b+y*a,v*d-w*c+z*a,x*d-y*c+z*b)

def representatives(values,key,count):
    used=set();out=[]
    for v in values:
        k=key(v)
        if k in used:continue
        used.add(k);out.append(v)
        if len(out)==count:break
    return out

def normals(values):
    return {normalize(difference(p,q)) for p,q in combinations(values,2)}

def sweep(name,A,B):
    D=coefficients(A,B);n=len(A)*len(B);s=n//2-1
    target=s+1
    assert len(D)>=target
    # Spread the initial choices over the sorted coefficients, reducing symmetry.
    first=[D[i*(len(D)-1)//(target-1)] for i in range(target)]
    H=normals(first);W2=set();rank1=[]
    for h in H:
        reps=representatives(D,lambda v:wedge(v,h),target)
        if len(reps)<target:rank1.append(h);continue
        for k in normals(reps):W2.add(normalize(wedge(h,k)))
    survivors=[];rational=set()
    for W in W2:
        assert any(W)
        reps=representatives(D,lambda v:fast_key(v,W),target)
        if len(reps)<target:
            survivors.append(W); continue
        keys=[fast_key(v,W) for v in reps]
        for f,k in combinations(keys,2):
            # Signs of the dual three-form yield its one-dimensional annihilator.
            u,v,w,z=difference(f,k);p=(z,-w,v,-u)
            if z and p[0]*p[3]==p[1]**2+p[2]**2:rational.add(normalize(p))
    bad=[];res_nonflat=0;rational_at_budget=0
    for p in rational:
        scale,x,y,_=p
        values={sum(h*k for h,k in zip(v,p)) for v in D}
        if len(values)>s:continue
        rational_at_budget+=1
        # Images before division by scale are integer sites.
        V=[(a*scale+c*x-d*y,b*scale+d*x+c*y) for a,b in A for c,d in B]
        if len(set(V))!=n:continue
        if any((a[0]-c[0])*(b[1]-c[1])==(a[1]-c[1])*(b[0]-c[0]) for a,b,c in combinations(V,3)):continue
        res_nonflat+=1;bad.append(p)
    return {'template':name,'sites_if_distinct':n,'counterexample_max_lengths':s,'all_profiles':len(D),
            'first_collision_directions':len(H),'surviving_rank_one_spaces':rank1,
            'second_collision_spans':len(W2),'surviving_rank_two_spaces':survivors,'rational_candidates':len(rational),'rational_at_budget_including_degeneracies':rational_at_budget,'actual_counterexample_parameters':bad}

if __name__=='__main__':
    for name,B in [('triangle',TRIANGLE),('scalene_triangle',SCALENE),('square',SQUARE)]:
        print(json.dumps(sweep(name,BASE,B)),flush=True)

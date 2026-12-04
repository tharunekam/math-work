"""Exact old spoke matches for punctured regular polygons at equally spaced angles.
Coordinates in Q(zeta_(2h))[x], x=exp(iθ/2). Every retained (e,s) is an axis
arising from two distinct seeds. All deleted vertices are enumerated afresh.
"""
from functools import cache
from itertools import combinations,permutations
from collections import Counter
import argparse,json
import sympy as sy
from sympy.polys.rings import ring


def run(h,t,e,s):
    K=sy.QQ.cyclotomic_field(2*h);R,x=ring('x',K);z=K.unit;zv=[K.one]
    for _ in range(1,2*h):zv.append(zv[-1]*z)
    # Clear Laurent denominators in every length and projection uniformly.
    L=2*t;unit=x**L
    def trace(a,b):return x**(L+a)*zv[b%(2*h)]+x**(L-a)*zv[-b%(2*h)]
    D=[2*unit-trace(0,2*j) for j in range(1,h//2+1)]+[2*unit-trace(2*l,2*j) for l in range(1,t) for j in range(h)]
    f=7-len(D);assert 0<=f<=1 and len(set(map(str,D)))==len(D)
    coords=[(p,j) for p in range(t) for j in range(h)];pr=[trace(2*p-e,2*j-s) for p,j in coords]
    unique=[];labels=[]
    for w in pr:
        if w not in unique:unique.append(w)
        labels.append(unique.index(w))
    needs=set()
    for I in combinations(range(len(coords)),8):
        if h==5 and any(sum(coords[i][0]==p for i in I)==5 for p in range(t)):continue # full pentagon theorem
        V=tuple(sorted({labels[i] for i in I}));
        if len(V)>=8:continue # physical distinctness follows quotient step order >2(t-1)
        for keep in combinations(V,len(V)-f):needs.add(keep)
    counts=Counter();left=[]
    # z^(2hj)=1 exactly when θ has quotient order dividing j. If the order
    # is 2t-1, the difference set is a subgroup, already a separate branch.
    bad=[x]+[x**(2*h*j)-1 for j in range(1,2*t)]
    @cache
    def cut(A,B,i,j,cc):
        a,b,c=unique[A],unique[B],unique[cc];v=a-b;u=D[j]-D[i]
        start=anchor(A,B,i,j);cov=R.one
        for d in D:
            lin=u*(a-c)+(D[i]-d)*v
            cov=cov.lcm(start.gcd(lin))
        return cov.sqf_part() if cov else R.zero
    @cache
    def anchor(A,B,i,j):
        a,b=unique[A],unique[B];v=a-b;u=D[j]-D[i]
        F=unit*u*u-a*u*v+(unit-D[i])*v*v
        return F.sqf_part() if F else R.zero
    for V in sorted(needs):
        A,B,*other=V
        for i,j in permutations(range(len(D)),2):
            counts['first_pair_assignments']+=1
            u=D[j]-D[i];v=unique[A]-unique[B]
            if u==v or u==-v:
                counts['excluded_assignment']+=1;continue
            G=anchor(A,B,i,j)
            for c in other:
                G=G.gcd(cut(A,B,i,j,c))
                if G.degree()==0:break
            if not G:
                left.append({'projection_labels':V,'old_pair_indices':[i,j],'degree':'all'});continue
            if G.degree()>0:
                for forbidden in (v,u,u-v,u+v,*bad):
                    G=G.exquo(G.gcd(forbidden))
                    if G.degree()==0:break
            if G.degree()>0:
                left.append({'projection_labels':V,'old_pair_indices':[i,j],'degree':G.degree(),'factors':[[[[int(z.numerator),int(z.denominator)] for z in coeff.to_list()] for coeff in G.monic().to_dense()]]})
            else:counts['excluded_assignment']+=1
    return {'h':h,'t':t,'e':e,'s':s,'seed_count':h*t,'fresh_slots':f,'kept_projection_masks':len(needs),'counts':dict(counts),'unresolved':left}


if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('h',type=int);a.add_argument('t',type=int);a.add_argument('e',type=int);a.add_argument('s',type=int);v=a.parse_args();print(json.dumps(run(v.h,v.t,v.e,v.s),indent=2))

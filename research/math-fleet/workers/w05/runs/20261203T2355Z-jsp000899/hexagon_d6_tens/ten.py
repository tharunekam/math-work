"""Four axial new sites near a regular hexagon with at most six squared lengths."""
import sys,json
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
import sympy as sy
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'hexagon_d7'))
from anchors import A,S,s3,reduce,dist,sub,det,radkey,m
old=set(A);roots=sy.Symbol('r');index=(-1,0,1)
def pins(r):return set(reduce(1+r*r+v*s3*r) for v in index)
def sites(r):return [m(w,(reduce(s3*r/2),r/2)) for w in S]
def lines(q):return [a for a in combinations(range(6),2) if det(sub(q,S[a[0]]),sub(S[a[1]],S[a[0]]))==0]

def run():
    hitr=set()
    for d in A:
        for v in index:
            for r in sy.solve(1+roots**2+v*s3*roots-d,roots):
                if r.is_positive and not lines(sites(r)[0]):hitr.add(r)
    R=sorted(hitr,key=str);P={r:pins(r) for r in R};assert all(len(P[r]-old)==2 for r in R)
    mixed=[]
    for r in R:
        b,c=P[r]-old
        for i,j in permutations(index,2):
            q=reduce((c-b)/((j-i)*s3));w=reduce(b-i*s3*q)
            if q.is_positive and not radkey(w-1-q*q) and pins(q).isdisjoint(old):mixed.append((r,q))
    assert not mixed
    # The all-old-hit cohort has only thirty candidate points, with two fresh
    # lengths each. Up to 3 fresh values are allowed, hence enumerate unions
    # of any subset of the five old-hit spectra before the coordinate graph.
    cohorts=set()
    for k in range(1,len(R)+1):
        for J in combinations(R,k):
            pool=old|set.union(*(P[r] for r in J))
            if len(pool)>6:continue
            pts=[q for r in J for q in sites(r)]
            edge={(i,j):dist(a,b) for (i,a),(j,b) in combinations(enumerate(pts),2)}
            for T in combinations(range(len(pts)),4):
                D=pool|{edge[a,b] for a,b in combinations(T,2)}
                if len(D)>6:continue
                X=S+tuple(pts[i] for i in T)
                if any(not det(sub(b,a),sub(c,a)) for a,b,c in combinations(X,3)):continue
                cohorts.add(tuple(sorted(str(r) for r in J)))
    zer=[]
    # Four of six sites at the same radius realize all three angular chords.
    # The circumradius squared r^2 must be old, or r^2=1+r^2±sqrt(3)r.
    for r in (sy.S(1),sy.sqrt(3),sy.S(2),s3/3):
        pset=pins(r);D=old|pset|{reduce(r*r*k) for k in A}
        if len(D)<=6 and not(pset&old) and not lines(sites(r)[0]):zer.append(str(r))
    return {'admissible_old_hit_radii':sorted(map(str,R)),'mixed_zero_and_old_hit_radius_pairs':mixed,'all_old_hit_four_point_cohorts':sorted(cohorts),'all_zero_old_hit_radii':zer}


if __name__=='__main__':print(json.dumps(run(),indent=2))

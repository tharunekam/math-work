"""Direct rational verification for the one exceptional pair of square phases."""
from fractions import Fraction as F
from collections import Counter
from itertools import combinations,permutations
import json


def run():
    rot=lambda q:(-q[1],q[0]);norm=lambda p:p[0]*p[0]+p[1]*p[1];sub=lambda p,q:(p[0]-q[0],p[1]-q[1]);dist=lambda p,q:norm(sub(p,q))
    S=[]
    for p in ((F(1),F(0)),(F(3,5),F(4,5))):
        for _ in range(4):S.append(p);p=rot(p)
    old={dist(a,b) for a,b in combinations(S,2)};assert len(old)==6
    dirs={}
    for p,q in combinations(S,2):
        d=rot(sub(p,q));v=d[0] or d[1];dirs[(d[0]/v,d[1]/v)]=True
    qs=set()
    for d in dirs:
        pr=[2*(d[0]*p[0]+d[1]*p[1]) for p in S]
        for a,b in combinations(set(pr),2):
            for i,j in permutations(old,2):
                r=(j-i)/(a-b);q=(r*d[0],r*d[1])
                if norm(q) in (0,1):continue
                if r*r*norm(d)-r*a+1!=i:continue
                if len(old|{dist(q,p) for p in S})>7:continue
                qs.add(q)
    obstructed={q:sum((q[0]-a[0])*(b[1]-a[1])==(q[1]-a[1])*(b[0]-a[0]) for a,b in combinations(S,2)) for q in qs};left=[q for q,c in obstructed.items() if not c]
    return {'square_phase':[3,4,5],'distinct_chord_bisectors':len(dirs),'old_squared_chords':sorted(map(str,old)),'noncentral_offcircle_with_compatible_spokes':len(qs),'seedline_count_histogram':dict(Counter(obstructed.values())),'remaining_coordinates':[[str(v) for v in q] for q in sorted(left)]}


if __name__=='__main__':print(json.dumps(run(),indent=2))

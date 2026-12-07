"""Count fixed-A completions with a memoized exact cover of the B triples."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import json
from check_medium_quotients import code,vec,bits,total
ROOT=Path(__file__).resolve().parent
def audit():
    cases=json.load(open(ROOT/'two-medium-quotient.json'))['cases'];seen=[]
    for i,c in enumerate(cases):
        holes=c['holes'];mid=total(holes)
        ab={code(((mid[0]+k)%3,*mid[1:]))for k in (1,2)}
        T=set(range(27))-set(holes);S=T-ab
        if len(S)!=21:seen.append(0);continue
        a=[];b=[];edges=[]
        for t in combinations(sorted(S),3):
            sw=total(t)
            if sw==(0,0,0):a.append(bits(t))
            if sw in [(1,0,0),(2,0,0)]:b.append(bits(t))
        for p in combinations(sorted(S),2):
            if p[0]//3==p[1]//3:edges.append(p)
        base=[]
        for t in combinations(edges,3):
            if len({x for p in t for x in p})<6:continue
            if any(sum(vec(p[0])[j]for p in t)%3 for j in (1,2)):continue
            base.append(tuple(map(bits,t)))
        fam=[tuple(x for x in a if x>>j&1)for j in range(27)]
        def coverA(v):
            if not v:yield ();return
            j=v.bit_length()-1
            for x in fam[j]:
                if x&v==x:
                    for rest in coverA(v^x):yield(x,*rest)
        count=0
        for cover in coverA(bits(S)):
            def safe(x):return all((x&y).bit_count()<=1 for y in cover)
            choices=[x for x in b if safe(x)]
            bypoint=[tuple(x for x in choices if x>>j&1)for j in range(27)]
            @lru_cache(maxsize=None)
            def ways(mask):
                if not mask:return 1
                return sum(ways(mask^x)for x in bypoint[mask.bit_length()-1]if x&mask==x)
            for x,y,z in base:
                if safe(x)and safe(y)and safe(z):count+=ways(bits(S)^(x|y|z))
        seen.append(count)
    expected=[list(map(int,line.split())) for line in open(ROOT/'complete-medium-counts.txt')]
    assert seen==[line[-1]for line in expected]
    return {'by_hole_orbit':seen,'all_labeled_pairs_of_medium_pencils':sum(s*c['orbit_size']for s,c in zip(seen,cases))}
if __name__=='__main__':print(json.dumps(audit()))

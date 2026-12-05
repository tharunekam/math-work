"""Independently check a direction packing and an explicit residual pencil at each point."""
from collections import Counter,defaultdict
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from statistics import median
import json,sys

def rows(p):return [tuple(map(int,t.split())) for t in p.read_text().splitlines()]
def profile(b):return (sum(1<=x<=13 for x in b),sum(14<=x<=26 for x in b))
def make_pairs(b):return list(combinations(sorted(b),2))

def check(packing_file, pencil_file):
    population=set(range(1,67))
    packing=rows(packing_file)
    assert all(len(b)==6 and len(set(b))==6 and set(b)<=population for b in packing)
    oldpairs={e for r in packing for e in make_pairs(r)}
    assert len(oldpairs)==15*len(packing)
    sec=[b for b in packing if 3 in profile(b)]
    secpair={e for b in sec for e in make_pairs(b)}
    for X in [set(range(1,14)),set(range(14,27))]:
        assert Counter(e for r in sec for e in combinations(sorted(X&set(r)),2))==Counter(combinations(sorted(X),2))
    assert len(sec)==52 and all(profile(b)!=(3,3) for b in sec)
    a=sum(profile(r)==(3,1) for r in sec)
    b=sum(profile(r)==(1,3) for r in sec)
    assert a+b==39
    caps={}
    for p in population:
        earlier=[b for b in packing if p in b]
        left=13-len(earlier)
        # A residual selected row has 0 or 1 point in each section.
        known=set(q for r in earlier for q in r)
        unseen=population-known-{p}
        x=left if p<=13 else len(unseen&set(range(1,14)))
        y=left if 14<=p<=26 else len(unseen&set(range(14,27)))
        caps[p]={(1,0):left-y,(0,1):left-x,(1,1):x+y-left}
        assert min(caps[p].values())>=0
    pencils=defaultdict(list)
    for row in rows(pencil_file):
        center=row[0]
        assert len(row)==6 and len(set(row))==6 and set(row)<=population
        assert set(make_pairs(row)).isdisjoint(oldpairs)
        k=profile(row)
        assert k in {(1,0),(0,1),(1,1)}
        assert all(caps[q][k]>0 for q in row)
        pencils[center].append(row)
    total=0;usage=Counter()
    for p in range(1,67):
        fixed=[r for r in packing if p in r]
        full=fixed+pencils[p]
        assert len(full)==13
        assert Counter(q for r in full for q in r if q!=p)==Counter(population-{p})
        assert Counter(profile(r) for r in pencils[p])==+Counter(caps[p])
        total+=len(pencils[p]);usage.update(tuple(sorted(r)) for r in pencils[p])
    agreement=sum(u*(u-1)//2 for u in usage.values())
    return dict(direction_blocks=len(packing),fixed_direction_pairs=len(oldpairs),uncovered_direction_pairs=2145-len(oldpairs),
                centers_with_explicit_complete_pencils=66,number_of_residual_pencil_rows=total,
                center_pairs_with_mutual_chosen_residual_block=agreement,explicitly_matched_center_pairs_including_fixed=len(oldpairs)+agreement,
                global_secant_cross_incidence=[a,b],necessary_global_exterior_only_rows=0,
                packing_sha256=sha256(packing_file.read_bytes()).hexdigest(),pencils_sha256=sha256(pencil_file.read_bytes()).hexdigest())
if __name__=='__main__':print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2])),indent=2))

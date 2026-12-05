"""Insert an integer point at each deleted rank, above all old secant lines."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
audit = run_path(str(here/'convex-check.py'))
area, hull = audit['area'], audit['hull']
points_source = audit['SOURCE']

def upper_point(old, rank):
    if rank == 0:
        x = old[0][0]-1
    elif rank == len(old):
        x = old[-1][0]+1
    else:
        x = (old[rank-1][0]+old[rank][0])//2
    height = max(y+Fraction((x-a)*(v-y),b-a) for (a,y),(b,v) in combinations(old,2))
    return (x,height.numerator//height.denominator+1)

def cup(turns, s):
    return all(turns[t] > 0 for t in combinations(s,3))

def main():
    source = points_source.read_bytes()
    cases = {}
    all_six = Counter()
    cases_with_all_signs = Counter()
    for key,coords in json.loads(source).items():
        case,rank = map(int,key.split('-'))
        old = [(2*x,y) for x,y in zip(coords['x'],coords['y'],strict=True)]
        p = upper_point(old,rank)
        points = old[:rank]+[p]+old[rank:]
        assert all(area(a,b,p)>0 for a,b in combinations(old,2))
        turns = {t: area(*(points[i] for i in t)) for t in combinations(range(16),3)}
        assert all(turns.values())
        retained = tuple(i for i in range(16) if i != rank)
        assert all(not cup(turns,s) for s in combinations(retained,5))
        signs = audit['TURNS'][case]
        failures = [a for a,x in signs.items() if x*turns[a,a+1,a+2]<0]
        expected_failures = [a for a,x in signs.items() if a<=rank<=a+2 and (1 if rank!=a+1 else -1)!=x]
        assert failures == expected_failures
        counts = Counter()
        for s in combinations(range(16),6):
            is_convex = len(hull(points,s))==6
            if rank in s:
                assert is_convex == cup(turns,tuple(i for i in s if i!=rank))
            assert not is_convex
            counts['with_insertion' if rank in s else 'old_only']+=1
        all_six.update(counts)
        if not failures:
            cases_with_all_signs[case]+=1
        cups = [s for s in combinations(range(16),5) if cup(turns,s)]
        assert all(rank in s for s in cups)
        if not failures:
            assert cups
        cases[key] = dict(new_point=list(p),retained_x_scale=2,failed_sign_starts=failures,
                          positive_fives=len(cups),first_positive_five=cups[0] if cups else None,
                          six_subsets=dict(counts),convex_sixes=0)
    summary = dict(cases=len(cases),full_six_sign_cases_by_pattern=cases_with_all_signs,
                   six_subsets_checked=all_six,convex_sixes=0)
    out = dict(points_sha256=sha256(source).hexdigest(),summary=summary,cases=cases)
    (here/'augment-check.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(summary))
if __name__=='__main__':
    main()

"""Exact finite checks for two-block placement and modular two-period lifts."""
from itertools import combinations, product
import json


def differences(a):
    return [y-x for x,y in combinations(sorted(a),2)]


def sidon(a):
    gaps = differences(a)
    return len(gaps) == len(set(gaps))


def main():
    sets = [a for k in range(1,7) for a in combinations(range(6),k) if sidon(a)]
    placement_checks = 0
    for a,b in product(sets,repeat=2):
        da,db = set(differences(a)),set(differences(b))
        forbidden = {u+x-y for u in da|db for x in a for y in b}
        for shift in range(max(a)-min(b)+1,13):
            full = set(a)|{shift+y for y in b}
            predicted = da.isdisjoint(db) and shift not in forbidden
            assert predicted == sidon(full)
            placement_checks += 1
    lift_checks = 0
    for v,marks in [(7,[0,1,3]),(13,[0,1,3,9]),(31,[0,1,3,8,12,18])]:
        assert sorted((x-y)%v for x in marks for y in marks if x!=y)==list(range(1,v))
        for choices in product(range(4),repeat=len(marks)):
            # 0 omit, 1 low only, 2 high only, 3 both.
            selected = {d+period*v for d,c in zip(marks,choices)
                        for period in (0,1) if (c>>period)&1}
            assert sidon(selected) == (choices.count(3)<=1)
            lift_checks += 1
    print(json.dumps({'placement_checks':placement_checks,'lift_checks':lift_checks,
                      'tested_periods':[7,13,31],
                      'scope':'Exact placement and lift equivalences. The asymptotic erasure conclusion uses the separate rectangle estimate.'},indent=2))

if __name__=='__main__':
    main()

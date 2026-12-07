"""Exact matroid bases and output-energy replay on disjoint weighted B_h rows."""
from collections import Counter
from itertools import combinations, product
from math import factorial,prod
from random import Random
import json
from verify_critical_gap_matrices import rref, ordinary


def rank(columns):
    return len(rref(columns)[1]) if columns else 0


def base_partition(columns,h):
    t=len(columns[0])
    bases={tuple(js) for js in combinations(range(len(columns)),t) if rank([columns[j] for j in js])==t}
    def rec(left,k):
        if k==0:
            return [] if not left else None
        first=min(left)
        for js in sorted(bases):
            if js[0]==first and set(js)<=left:
                rest=rec(left-set(js),k-1)
                if rest is not None:
                    return [list(js)]+rest
        return None
    return rec(set(range(len(columns))),h)


def overload(columns,h):
    for k in range(1,len(columns)+1):
        for js in combinations(range(len(columns)),k):
            if len(js)>h*rank([columns[j] for j in js]):
                return list(js)
    return None


def count_energy(columns,h,roles):
    H=Counter()
    for assignment in product(*(sorted(pool) for pool in roles)):
        point=tuple(sum(a*c[i] for a,c in zip(assignment,columns)) for i in range(len(columns[0])))
        H[point]+=prod(pool[a] for pool,a in zip(roles,assignment))
    E=sum(v*v for v in H.values())
    upper=factorial(h)**len(columns[0])*prod(sum(v*v for v in pool.values()) for pool in roles)
    assert E<=upper
    return E,upper


def main():
    rng=Random(29063)
    counts={}
    for h,t,alphabet,tries,row in [(2,2,(-1,0,1),200,(0,1,4,10,12)),
                                  (3,2,(-2,-1,0,1,2),120,(0,3,8,26,43,107,161)),
                                  (2,3,(-1,0,1),100,(0,1,4,10))]:
        assert ordinary(row,h)
        stored=failed=energy=0
        while stored<tries:
            columns=[tuple(rng.choice(alphabet) for _ in range(t)) for _ in range(h*t)]
            if rank(columns)<t:
                continue
            bs=base_partition(columns,h)
            bad=overload(columns,h)
            assert (bs is None)==(bad is not None)
            stored+=1
            failed+=int(bad is not None)
            if bs is not None:
                pools=[{a:rng.choice((-3,-2,-1,1,2,3)) for a in rng.sample(row,3)} for _ in columns]
                count_energy(columns,h,pools)
                energy+=1
        counts[f'h{h}_rank{t}']={'matrices':stored,'without_base_partition':failed,'weighted_energies':energy}
    columns=[(1,0),(1,0),(1,1),(1,1),(0,1),(0,1)]
    out={'rational_base_partition':base_partition(columns,3),'overload':overload(columns,3)}
    rows=[{v:1 for v in (0,3,8,26,43,107,161)} for _ in columns]
    out['unweighted_energy'],out['upper']=count_energy(columns,3,rows)
    return {'random_exact_tests':counts,'nontriangular_example':out}


if __name__=='__main__':
    print(json.dumps(main(),indent=2))

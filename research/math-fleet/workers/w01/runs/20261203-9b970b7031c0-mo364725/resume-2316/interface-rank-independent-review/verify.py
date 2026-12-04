"""Exact arithmetic and finite genuine-incidence checks for the two audited notes."""
from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
import json
from math import comb, prod
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
AUTHOR = ROOT/'signed-basis'/'n4-interface'


@cache
def min_squares(n, mass):
    # List the cheapest marginal increases for adding one unit to n bins.
    # The sorted increments are 1 repeated n times, 3 repeated n times, etc.
    # Prefixes can always be realized by round-robin addition.
    return sum(2*(i//n)+1 for i in range(mass))


def square_bounds():
    results=[]
    for h in range(2,14):
        pairs=comb(h,2)
        scores={}
        for k in range(h,h*h+1):
            deg_sq=min_squares(h,k)
            row_pair_bound=(k*k-deg_sq)//2
            overlap_min=(deg_sq-k)//2
            scores[k]=Fraction(row_pair_bound-min_squares(pairs,overlap_min),pairs)
        upper=max(scores.values())
        b=next(e for e in range(h+1) if 2**e>h)
        lower=2**(h-b)*3**(b+1)
        comparison=upper.numerator**h < upper.denominator**h * lower**4
        if h<=12:
            assert comparison
        results.append(dict(h=h,all_maximizing_K=[k for k,v in scores.items() if v==upper],
                            mean_upper=str(upper),binary_support_bound=b,det_lower=lower,strict=comparison))
    original=json.loads((AUTHOR/'small-interface-receipt.json').read_text())
    assert len(original)==11
    for o,r in zip(original,results):
        assert (o['h'],o['K'],o['compound_mean_upper'],o['failed_cut_divisor_lower']) == (
            r['h'],r['all_maximizing_K'][0],r['mean_upper'],r['det_lower'])
    return results


def gram_arithmetic():
    positions=Counter(p.index(0) for p in permutations(range(5)))
    assert positions=={l:24 for l in range(5)}
    bounds=[Fraction(4)-Fraction(l,l+3) for l in range(5)]
    assert prod(bounds)==648 and 3**5<648
    # Exponents of 2 and 3 in [4 (3/2)^(8/7) / sqrt(3)]^70 / 648^14.
    two=70*2-70*8//7-14*3
    three=70*8//7-70//2-14*4
    ratio=Fraction(2)**two * Fraction(3)**three
    assert ratio==Fraction(2**18,3**11)>1
    return dict(permutations_per_rank=[positions[i] for i in range(5)],squared_distance_bounds=list(map(str,bounds)),
                five_factor_product=prod(bounds).numerator,exact_strict_ratio=str(ratio))


def sign_incidence(row,col):
    if not row.issubset(col) or len(col)!=len(row)+1:
        return 0
    return (-1)**sorted(col).index(next(iter(col-row)))


def det(matrix):
    if len(matrix)==1:
        return matrix[0][0]
    return sum((-1)**j*n*det([r[:j]+r[j+1:] for r in matrix[1:]]) for j,n in enumerate(matrix[0]) if n)


def minority_factorization():
    simplex=frozenset(range(5))
    tet=[simplex-{v} for v in range(5)]
    tri=[frozenset(v) for v in combinations(range(5),3)]
    entries=0
    cases=Counter()
    for omitted in range(32):
        retained_rows=[r for r in tri if all(not r.issubset(tet[i]) for i in range(5) if omitted>>i&1)]
        for red in range(32):
            blue=31^red
            minority=red if red.bit_count()<blue.bit_count() else blue
            global_sign=1 if minority==red else -1
            cases[minority.bit_count()]+=1
            for r in retained_rows:
                pairs=[sign_incidence(r,t)*sign_incidence(t,simplex) for t in tet]
                assert sorted(x for x in pairs if x)==[-1,1]
                actual=sum(pairs[i] for i in range(5) if red>>i&1 and not omitted>>i&1)
                factored=global_sign*sum(pairs[i] for i in range(5) if minority>>i&1)
                assert actual==factored
                entries+=1
    return dict(color_omission_patterns=32**2,retained_row_entries_compared=entries,
                patterns_by_minority_size={str(i):n for i,n in sorted(cases.items())})


def cycle_histogram(size):
    """All cyclic tetrahedron sequences up to labels of vertices as they first appear.

    Fix the first tetrahedron. Its successors exchange a vertex for an existing
    unused vertex or a uniquely named fresh one. Distinct endpoints U,V can lie in
    one 4-simplex exactly when their union has size five. Restrict to columns
    containing just their two endpoints among the equally colored cycle nodes.
    """
    initial=frozenset(range(4))
    hist=Counter()
    def visit(path,ground):
        if len(path)==size:
            if len(path[-1]|initial)!=5:
                return
            cols=[p|q for p,q in zip(path,path[1:]+(initial,))]
            if len(set(cols))!=size or any(sum(t<=u for t in path)!=2 for u in cols):
                return
            minor=[[sign_incidence(t,u) for u in cols] for t in path]
            hist[abs(det(minor))]+=1
            return
        last=path[-1]
        for out in last:
            for incoming in set(range(ground+1)).difference(last):
                nxt=(last-{out})|{incoming}
                if nxt not in path:
                    visit(path+(nxt,),max(ground,incoming+1))
    visit((initial,),4)
    return dict(sorted(hist.items()))


def main():
    squares=square_bounds()
    cycles={n:cycle_histogram(n) for n in (3,4,5)}
    assert all(h=={0:next(iter(h.values()))} for h in (cycles[3],cycles[4]))
    assert cycles[5].get(2,0)>0
    smooth=sorted([2**i*3**j for i in range(10) for j in range(7) if 2**i*3**j<=511])
    v2=max(next(i for i in range(10) if n%2**(i+1)) for n in smooth)
    v3=max(next(i for i in range(7) if n%3**(i+1)) for n in smooth)
    assert (v2,v3)==(8,5)
    inputs=[AUTHOR/'SMALL-INTERFACE-TWO-PRIME.md',AUTHOR/'SMALL-TREE-OBSTRUCTION.md',
            AUTHOR/'verify_small_interfaces.py',AUTHOR/'small-interface-receipt.json',
            AUTHOR/'NINE-ELEMENT-UNIT-BASES.md',ROOT/'signed-basis'/'SHARP-SIMPLICIAL-RANK.md',
            ROOT/'signed-basis'/'PRESCRIBED-APEX-PRIME-PAIRS.md',
            ROOT/'nine-minor-independent-review'/'SHA256SUMS',ROOT/'apex-pair-review'/'SHA256SUMS']
    return dict(inputs={str(p.relative_to(ROOT)):sha256(p.read_bytes()).hexdigest() for p in inputs},
                orders_2_through_12=squares[:-1],next_order_arithmetic_only=squares[-1],
                smooth_indices_le511=dict(count=len(smooth),max_v2=v2,max_v3=v3),
                tetrahedron_gram=gram_arithmetic(),minority_factorization=minority_factorization(),
                cycles_by_length_and_absolute_det=cycles)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))

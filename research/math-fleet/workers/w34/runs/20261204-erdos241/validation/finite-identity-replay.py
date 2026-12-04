from itertools import combinations, combinations_with_replacement
from math import comb
def is_b3(A):
    sums = [sum(t) for t in combinations_with_replacement(A,3)]
    return len(sums) == len(set(sums))
counts = {}
checked = 0
max_k = 0
for k in range(0,14):
    for tup in combinations(range(13),k):
        if not is_b3(tup):
            continue
        A = set(tup)
        D = {a-b for a in A for b in A}
        signed = [a+b-c for a,b in combinations_with_replacement(tup,2) for c in tup if c != a and c != b]
        assert len(signed) == len(set(signed))
        assert set(signed).isdisjoint(A)
        assert len(signed) == k*k*(k-1)//2
        for a in A:
            for b in A:
                if a == b:
                    continue
                d = a-b
                L = {a-v for v in A}
                R = {w-b for w in A}
                assert D & {x+d for x in D} == L | R
                assert L & R == {0,d}
                assert len(D & {x+d for x in D}) == 2*k-2
        checked += 1
        counts[k] = counts.get(k,0)+1
        max_k = max(max_k,k)
print({"domain":"all subsets of {0,...,12}","b3_sets_checked":checked,"counts_by_size":counts,"maximum_cardinality":max_k,"identities_checked":["signed_sum_injectivity","signed_sum_exclusion","signed_sum_count","exact_difference_intersection","overlap_two_endpoints"]})

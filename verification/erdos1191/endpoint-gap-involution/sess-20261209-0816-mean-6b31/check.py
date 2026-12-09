from fractions import Fraction as Q
from itertools import combinations
from math import isqrt

sets = comparisons = bands = recurrences = 0
for mask in range(1 << 14):
    A = [x for x in range(1, 15) if mask >> (x-1) & 1]
    pairs = list(combinations(A, 2))
    code = {y-x: x for x, y in pairs}
    if len(code) != len(pairs):
        continue
    sets += 1
    F = [sum(x <= 4**k for x in A) for k in range(6)]
    a = [Q(F[k], 2**k) for k in range(6)]
    T = [sum(a[:k+1]) for k in range(6)]
    W = [F[0] + sum(Q(F[j]-F[j-1], 2**j) for j in range(1, k+1)) for k in range(6)]
    for k in range(5):
        N = 4**k
        S = sum(isqrt(N//b) for d,b in code.items() if d <= N)
        weights = [isqrt(N//x) for x in A if x <= N]
        assert W[k] == a[k] + Q(1, 2)*sum(a[:k])
        assert T[k]/2 <= W[k] <= T[k]
        assert 2**k*W[k] <= sum(weights) <= 2**(k+1)*W[k]
        assert Q(F[k]-1,2)*sum(weights) <= S <= F[k+1]*sum(weights)
        assert Q(F[k]-1,2*2**k)*W[k] <= Q(S,N) <= 4*a[k+1]*W[k]
        assert S == sum(isqrt(N//x)*sum(x < y <= x+N for y in A) for x in A if x <= N)
        if k:
            diff = T[k]**2-T[k-1]**2
            assert a[k]*T[k] <= diff <= 2*a[k]*T[k]
            recurrences += 1
        comparisons += 1
        for i in range(k+1):
            for j in range(i,k+1):
                B = sum(isqrt(N//b) for d,b in code.items() if d<=N and 4**i<b<=4**j)
                w = W[j]-W[i]
                assert w == sum(a[i:j])/2+a[j]-a[i]
                assert (F[k]-F[j])*2**k*w <= B <= F[k+1]*2**(k+1)*w
                bands += 1
print({'ground_set': '[1,14]', 'subsets_enumerated': 2**14, 'sidon_subsets': sets, 'dyadic_comparisons': comparisons, 'cumulative_square_checks': recurrences, 'band_comparisons': bands, 'arithmetic': 'exact integers and rational Fractions', 'status': 'all assertions passed'})

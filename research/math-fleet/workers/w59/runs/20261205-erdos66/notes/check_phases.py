"""Verify the three phase constants and the sharp one-unit mixed-row bound."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
import json
import sys
from check_balanced import binary_words, square_rows


def phase(m, q):
    M = 4**m
    N = q*M
    words = binary_words(m+1)
    exponents = [j*j for j in range(isqrt(m)+1)]
    D = [2*4**k for k in exponents if 2*4**k < N]
    E = [4**k for k in exponents if 4**k < N]
    safe = sum(k <= m-2 for k in exponents)
    X = {u+d for u in words for d in D if u+d < N}
    Y = {2*u+e for u in words for e in E if 2*u+e < N}
    rX, rY, rA = (square_rows(s, N) for s in (X,Y,X|Y))
    shifts = sorted(d+e for d in D for e in E if d+e < N)
    assert len(set(shifts)) == len(shifts) and set(shifts) == X&Y
    cx = [0,1,3,4][q]
    cy = [0,Fraction(3,4),1,Fraction(5,2)][q]
    U, V = {u for u in words if u<N}, {2*u for u in words if 2*u<N}
    assert sum(square_rows(U,N)) == cx*M
    assert sum(square_rows(V,N)) == cy*M
    assert cx*M*safe**2 <= sum(rX) <= cx*M*len(D)**2
    assert cy*M*safe**2 <= sum(rY) <= cy*M*len(E)**2
    mixed_mass = sum(N-s for s in shifts)
    exception_mass = exception_count = worst_loss = mixed_total = 0
    for n in range(N):
        baseline = 2*bisect_right(shifts,n)
        mixed_total += baseline
        worst_loss = max(worst_loss,baseline-rA[n])
        assert rA[n] >= baseline-1
        if rA[n] != baseline:
            assert rX[n]+rY[n] > 0
            exception_count += 1
            exception_mass += rA[n]
    assert mixed_total == 2*mixed_mass
    if N>6:
        assert rA[6]==3 and bisect_right(shifts,6)==2 and worst_loss==1
    return dict(m=m,q=q,N=N,unshifted_xx=cx*M,unshifted_yy=int(cy*M),
                shifted_xx=sum(rX),shifted_yy=sum(rY),mixed=mixed_mass,
                union_mass=sum(rA),disagreement_rows=exception_count,
                disagreement_mass=exception_mass,largest_mixed_deficit=worst_loss)


if __name__ == "__main__":
    if sys.flags.optimize:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps([phase(m,q) for m in range(1,9) for q in (1,2,3)],indent=2))

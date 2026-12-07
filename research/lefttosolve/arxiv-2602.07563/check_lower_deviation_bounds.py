"""Test the lowest-k-edges lower bound and matching-sum upper bound exactly."""
from fractions import Fraction as Q
from math import comb, factorial, prod
from check_subboard_free_energy import transform


if __name__ == "__main__":
    tested = 0
    for k in range(1, 9):
        for m in range(k, k+5):
            for n in range(k, k+5):
                number = comb(m,k)*comb(n,k)*factorial(k)
                for t in (Q(0), Q(1,2), Q(k), Q(10*k), Q(100*k)):
                    upper = number / (1+t)**k
                    lower = upper * prod(Q(j)/(j+Q(m*n-k)/(1+t)) for j in range(1,k+1))
                    value = transform(k,m,n,-t)
                    assert lower <= value <= upper
                    if k==1:
                        assert lower == value
                    tested += 1
    print(f"{tested} exact two-sided physical bounds; rank-one lower bounds all equalities")

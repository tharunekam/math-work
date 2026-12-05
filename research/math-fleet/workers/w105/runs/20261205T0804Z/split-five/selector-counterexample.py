"""An exact counterexample to always solving the least-exponent ternary target.

For n = 3_486_794_951 the largest allowed k is 1 and the unique selector
exponent in [0,10) is b=0. The ternary quotient and its exceptional pure
branches all fail. The full Sun predicate holds with a=0 and b=1.
Run with Python 3. No external packages are required.
"""
from math import isqrt


SMALL = 214
QUOTIENT = 139_471_798
N = 3_486_794_951
# Entry (p,e) supplies the exact odd valuation v_p(m - 4^c 25^d).
# Each row fixes c (0 or 1); its entries are in increasing order of d.
SMALL_ROWS = [[(3, 1), (3, 3)], [(3, 1), (3, 1)]]
LARGE_ROWS = [[(3, 1), (3, 1), (3, 3), (3, 1), (3, 1), (2111, 1)],
              [(3, 5), (3, 1), (3, 1), (7, 1), (3, 1), (3, 1)]]


def require(flag, message):
    if not flag:
        raise ValueError(message)


def inert_obstruction(residual, p, e):
    require(p % 4 == 3 and all(p % i for i in range(2, isqrt(p)+1)),
            "invalid inert prime")
    require(residual > 0 and e > 0 and e % 2 == 1 and
            residual % (p**e) == 0 and residual % (p**(e+1)) != 0,
            "valuation certificate does not match")
    # An odd valuation rules out a binary norm. Directly verify that -1
    # is a nonsquare at each supplied prime, the fact used in the descent.
    require(all(i*i % p != p-1 for i in range(p)), "-1 has a square root")


def certify_quotient(m, rows):
    require(m % 8 == 6 and m % 25 != 0, "wrong quotient class")
    square_mod8 = {i*i % 8 for i in range(8)}
    require(6 not in {(s+t) % 8 for s in square_mod8 for t in square_mod8},
            "modulo-eight exclusion for c >= 2 failed")
    for c, row in enumerate(rows):
        s = 4**c
        for p,e in row:
            require(s <= m, "unneeded offset")
            inert_obstruction(m-s, p, e)
            s *= 25
        require(s > m, "uncovered offset")


def binary_witness(total):
    for x in range(isqrt(total//2)+1):
        y = isqrt(total-x*x)
        if x*x+y*y == total:
            return x,y
    return None


def direct_ternary(m):
    # Independent enumeration of all exponents and all x <= y.
    power_four = 1
    while power_four <= m:
        offset = power_four
        while offset <= m:
            if binary_witness(m-offset) is not None:
                return True
            offset *= 25
        power_four *= 4
    return False


def main():
    require(all(direct_ternary(m) for m in range(6,SMALL,8) if m%25),
            "smaller eligible missing ternary")
    certify_quotient(SMALL, SMALL_ROWS)
    certify_quotient(QUOTIENT, LARGE_ROWS)
    require(N == 1 + 25*QUOTIENT and N % 8 == 7 and N % 5 == 1,
            "wrong selector input")
    require(9**10 <= N < 9**250, "largest allowed k must be 1")
    require([b for b in range(10) if 9**b % 25 == N%25] == [0],
            "wrong selector exponent")
    inert_obstruction(N-1-1, 11, 1)
    inert_obstruction(N-1-4, 3, 1)
    # N-1 = 25m is again 6 modulo 8. For d=0 the only possible
    # restricted-square offsets are therefore 1 and 4, both treated above.
    require((N-1)%8 == 6, "wrong pure branch class")
    require(not any(direct_ternary(m) for m in (SMALL,QUOTIENT,N-1)),
            "direct square-root enumeration found a ternary witness")
    require(N == 3**2 + 25**2 + 8691**2 + 58406**2, "invalid full Sun witness")
    print("First missing eligible ternary is 214.")
    print("For n=3486794951, k=1, b=0, m=139471798: quotient and both pure branches excluded.")
    print("Exhaustive check: no representation with first root 1; changing to first root 3 works.")


if __name__ == "__main__":
    main()

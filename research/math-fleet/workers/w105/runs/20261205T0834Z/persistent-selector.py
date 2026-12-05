"""Replay the arithmetic for a five-adic selector with a persistent failed core.

Write T(t) for t = (2^c 5^d)^2 + x^2 + y^2 and P(t) for the case d=0.
For every k >= 1 put E = 10*25^(k-1), L = 9^E, D = 214*25^k.
Choose the least s >= 0 with N = 1 + D*4^s >= L. Then s >= 1: D+1 < L
at k=1, and replacing k by k+1 multiplies D by 25 and raises L to 25.
Minimality gives L <= N < 4L < L^25, proving k is the maximal selector
depth. The order of 9 modulo 5^h is 2*5^(h-1). Indeed v5(81-1)=1;
the binomial expansion shows that taking the fifth power of 1+5^h u,
5 not dividing u, increases the valuation of its difference from 1 by
exactly one, while powers coprime to 5 preserve the valuation. The order
modulo 5 is 2. Thus b=0 is unique in [0,E) with 9^b = N modulo 25^k.
Also v5(N-1)=2k, as 5 does not divide 214*4^s. These statements apply to
all k by these arguments; the numerical records at k=4,5 are examples.

If 4 divides a sum of three squares, all three roots are even (mod 4).
Dividing them by 2 preserves the restricted root shape. Hence multiplying
the target by 4^s preserves both T and P in both directions. The quotient
214*4^s fails T by the certificate for 214 below. The fixed first root
1 fails for k=1,2,3, and succeeds for every k>=4. To see this use
T(25t) iff P(25t) or T(t). With d>0, the offset has a factor of 25, and
a binary norm divisible by 25 stays a binary norm on division by 25.
For an elementary verification, if 5 divides x^2+y^2 choose a sign with
y = +/-2x modulo 5. Multiplying x+iy by 2+i or 2-i, with the matching
sign, makes both coordinates divisible by 5. After dividing by 5 their
squares sum to (x^2+y^2)/5. Apply this twice, taking absolute values. The reverse
implication for T(t) scales its roots by 5. Iteration therefore reduces
the fixed-first-root problem to 214 and the pure layers 214*25^j for
1<=j<=k. The first successful layer is j=4. For k>=4 an explicit triple
is (2,1815,8961) multiplied by 2^s*5^(k-4). No assertion about the
individual pure layers with j>4 is needed.

There is also an entire failed first-root branch at every k: take N'=16^E.
The fixed inequalities 9<=16<9^25 give maximal depth k, and Euler's theorem
gives 4^(2E)=1 modulo 25^k because phi(25^k)=2E. Thus b=0 again. But
N'-1 is 7 modulo 8 and therefore fails even unrestricted ternary squares.
Four copies of 2^(2E-1) represent N' with the allowed root shapes.

Run with Python 3 and compare its standard output to persistent-selector.json.
Only small residues, bit lengths, exponents, and explicit finite data are printed.
"""

import json
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def obstruction(value, prime, exponent):
    require(prime % 4 == 3 and all(prime % d for d in range(2, isqrt(prime) + 1)),
            "invalid inert prime")
    require(all(a*a % prime != prime-1 for a in range(prime)), "square root of -1")
    require(exponent % 2 == 1 and value > 0 and value % prime**exponent == 0
            and value % prime**(exponent + 1) != 0, "incorrect odd valuation")
    return {"prime": prime, "valuation": exponent}


def binary_witness(value):
    for x in range(isqrt(value // 2) + 1):
        y = isqrt(value - x*x)
        if x*x + y*y == value:
            return [x, y]
    return None


def finite_checks():
    squares = {a*a % 8 for a in range(8)}
    require(6 not in {(x+y) % 8 for x in squares for y in squares}, "mod 8")
    require(7 not in {(x+y+z) % 8 for x in squares for y in squares for z in squares},
            "ternary squares modulo 8")
    # Each target is 6 mod 8, so any restricted root divisible by 4 is impossible.
    core = {}
    for root, exponent in ((1, 1), (2, 1), (5, 3), (10, 1)):
        value = 214 - root*root
        require(binary_witness(value) is None, "core has a witness")
        core[root] = obstruction(value, 3, exponent)
    require(25**2 > 214, "more core roots to check")
    layers = []
    for j, pair in enumerate([((3, 1), (3, 5)), ((7, 1), (3, 1)),
                              ((3, 1), (3, 1)), ((3, 1), None)], 1):
        value = 214 * 25**j
        require(value % 8 == 6, "wrong layer class")
        checks = {}
        for root, obstruction_data in zip((1, 2), pair):
            residual = value - root*root
            xy = binary_witness(residual)
            if obstruction_data is None:
                require(xy == [1815, 8961], "incorrect positive layer")
                checks[root] = {"free_roots": xy}
            else:
                require(xy is None, "unexpected pure witness")
                checks[root] = obstruction(residual, *obstruction_data)
        layers.append({"j": j, "target": value, "by_dyadic_root": checks})
    return core, layers


def selector_example(k):
    modulus = 25**k
    period = 10 * 25**(k-1)
    threshold = 9**period
    coefficient = 214 * modulus
    needed = (threshold - 1 + coefficient - 1) // coefficient
    s = ((needed - 1).bit_length() + 1) // 2
    n = 1 + (coefficient << (2*s))
    previous = 1 + (coefficient << (2*s-2))
    require(previous < threshold <= n < 4*threshold, "wrong least dyadic exponent")
    require(n % 8 == 1 and (n-1) % modulus == 0 and (n-1) % (5*modulus) != 0,
            "wrong selector input class")
    require(pow(9, period, modulus) == 1 and pow(9, period//2, modulus) != 1
            and pow(9, period//5, modulus) != 1, "incorrect multiplicative order")
    require(pow(9, period, 5*modulus) == 1 + modulus, "incorrect lifted period")
    require(n % (25*modulus) == 1 + modulus * (214*pow(4, s, 25) % 25),
            "input residue mismatch")
    require(9 <= 16 < 9**25 and pow(16, period, modulus) == 1
            and (pow(16, period, 8)-1) % 8 == 7, "failed full-branch example")
    root_exponent = 2*period - 1
    require(2 + 2*root_exponent == 4*period, "incorrect four equal roots")
    return {"k": k, "period": period, "minimal_dyadic_exponent_s": s,
            "bit_lengths": {"previous_input": previous.bit_length(),
                            "threshold": threshold.bit_length(), "input": n.bit_length()},
            "input_mod_25_to_k_plus_1": n % (25*modulus),
            "quotient_mod_25": 214*pow(4, s, 25) % 25,
            "order_checks_mod_25_to_k": [pow(9, d, modulus)
                                         for d in (period, period//2, period//5)],
            "nine_to_period_mod_5_to_2k_plus_1": pow(9, period, 5*modulus),
            "separate_full_branch_failure": {"input_bit_length": 4*period + 1,
                "input_mod_25_to_k": pow(16, period, modulus),
                "residual_mod_8": (pow(16, period, 8)-1) % 8,
                "four_equal_roots_each_two_to_the_power": root_exponent}}


def main():
    core, layers = finite_checks()
    print(json.dumps({"core_target": 214, "core_by_restricted_root": core,
                      "pure_layers": layers,
                      "selector_examples": [selector_example(k) for k in (4, 5)]}, indent=2))


if __name__ == "__main__":
    main()

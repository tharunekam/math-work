"""Exact rational certificates for three balanced-support dense-tuple estimates."""
from fractions import Fraction
from math import comb


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def quick(k, f, s, r):
    block, extra = divmod(s, 4)
    return Fraction(choose(4*k, s) * choose(f*block, r)**(4-extra)
                    * choose(f*(block+1), r)**extra, choose(f*k, r)**3)


def decreasing_at_cutoff(f, cutoff, base):
    return base * Fraction(f*(cutoff+1)+1, f*cutoff+1)**3 < 1


def run():
    F = Fraction
    # Each tuple contains f, the cutoff, an upper bound on C and an upper bound on R.
    three = (5, 180, 10800, F(5,6))
    even = (7, 22, 500000, F(1,4))
    first_half = (7, 400, 300000, F(9,10))

    triple_c = 9 * F(15,7)**10 * F(7,8)**4
    triple_r_cubed = F(4,3)**12 * 27 * F(15,7)**15 * F(7,8)**8 * F(13,15)**45 * F(2,13)**6
    assert triple_c < three[2] and triple_r_cubed < three[3]**3

    even_c = 9 * F(7,3)**14 * F(3,4)**4
    even_r = 3 * F(4,3)**4 * F(7,3)**7 * F(3,4)**4 * F(6,7)**21 / 6**3
    assert even_c < even[2] and even_r < even[3]

    half_c_upper = 3 * F(7,4)**7 * F(4,3)**3 * F(25,3)**3
    half_r_fourth = (3 * F(4,3)**7 * F(7,4)**7 * F(25,28)**21)**4 * F(3,25)**9
    assert half_c_upper < first_half[2] and half_r_fourth < first_half[3]**4

    for f, cutoff, c, base in (three, even, first_half):
        assert c * (f*cutoff+1)**3 * base**cutoff < 1
        assert decreasing_at_cutoff(f, cutoff, base)

    triple_cases = range(9, 180, 3)
    half_cases = range(73, 400)
    assert all(quick(k,5,k+2,2*k//3+1) < 1 for k in triple_cases)
    assert all(quick(k,7,k+1,(3*k+3)//4) < 1 for k in half_cases)
    print(f"three rational tails, {len(triple_cases)} triple cases, {len(half_cases)} first-half cases")


if __name__ == "__main__":
    run()

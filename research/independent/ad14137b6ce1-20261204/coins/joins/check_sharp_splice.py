"""End-charged pressure for max-theta dual, using the exact 14 interval certificate."""

from fractions import Fraction as F

from check_dual_pressure import SCALE, TILT, candidate, partition, upper_power


def main():
    parts = []
    partition(F(0), F(1, 2), parts)
    total = 0
    for lo, hi in parts:
        th = (lo + hi) / 2
        p, d = th.as_integer_ratio()
        v, _, _, _ = candidate(th)
        # Theta<=1/2 starts suffix potential with terminal costs (0,theta):
        # Delta_initial=p and terminal output uses input carry zero.
        direct = F(v[-1], min(v))
        # Theta>=1/2 complements inputs and starts in carry one. Reflected
        # terminal prices are (1-theta,0), hence initial Delta=-(d-p).
        # Its additive starting price plus the final Delta/d has exponent i/d.
        reflected = max(F(upper_power(F(TILT * i, d)) * v[0], SCALE * v[i])
                        for i in range(d + 1))
        # Each complete path has at most l+1 coins, including terminal. The
        # l factors are already paid for by the original matrix certificate.
        extra = F(upper_power(TILT * (hi-lo)/2), SCALE)
        total += extra * (direct + reflected)
    assert total < 1 << 13
    print('Sum of endpoint and interval constants < 2^13; exception factor < 2^25.')


if __name__ == '__main__':
    main()

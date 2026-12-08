"""Verify the small lattice certificates for the two repeated-41 rotation bounds.

Run with Python 3. No third-party modules or floating-point computations are used.
"""
from fractions import Fraction
from math import gcd
import json


SCALE = 10**30
SLOPE = 357552004618083693165971307522
OFFSET_FIVE = 321928094887362347870319429489
WIDTH = 86559105706133573143891833
P, Q = 1186, 3317
DEFECT = P * SCALE - Q * SLOPE


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ln_interval(x, terms=160):
    """Integrate 1/(1-y) with y=1-1/x. Enclose the positive tail geometrically."""
    y = 1 - 1 / x
    require(0 <= y <= Fraction(1, 2), "series argument")
    total, power = Fraction(0), y
    for j in range(1, terms + 1):
        total += power / j
        power *= y
    return total, total + power / ((terms + 1) * (1 - y))


def base_two_cell(x, expected):
    low, high = ln_interval(x)
    denominator_low, denominator_high = ln_interval(Fraction(2))
    lower = SCALE * low / denominator_high
    upper = SCALE * high / denominator_low
    require(expected < lower <= upper < expected + 1, "incorrect base-two cell")
    return lower, upper


def ceil_div(a, b):
    return -((-a) // b)


def staircase(offset, first, last, *, guard=2, cap=WIDTH + 1):
    """Find every exponent with a possibly admissible signed residual.

    Let R=offset+v*SLOPE-u*SCALE, with u any integer. We look for
    -(v+guard) <= R <= cap. With offset*Q=c*SCALE+E and
    z=P*v-Q*u+c we have Q*R=SCALE*z+E-DEFECT*v. The congruence
    for v and the two linear inequalities are jointly sufficient.
    """
    c, e = divmod(Q * offset, SCALE)
    require(gcd(P, Q) == 1 and DEFECT > Q, "lattice basis")
    inv = pow(P, -1, Q)
    z_low = ceil_div(-Q * (last + guard) - e + DEFECT * first, SCALE)
    z_high = (Q * cap - e + DEFECT * last) // SCALE
    certificate, hits = [], []
    for z in range(z_low, z_high + 1):
        lower = max(first, ceil_div(SCALE * z + e - Q * cap, DEFECT))
        upper = min(last, (SCALE * z + e + Q * guard) // (DEFECT - Q))
        residue = inv * (z - c) % Q
        first_in_class = lower + (residue - lower) % Q
        certificate.append(dict(z=z, lower=lower, upper=upper,
                                residue=residue, first_in_class=first_in_class))
        for v in range(first_in_class, upper + 1, Q):
            u, remainder = divmod(P * v + c - z, Q)
            require(remainder == 0, "nonintegral quotient")
            r = offset + v * SLOPE - u * SCALE
            require(Q * r == SCALE * z + e - DEFECT * v, "lattice identity")
            require(-v - guard <= r <= cap, "signed corridor")
            hits.append((v, u, r))
    return sorted(hits), certificate


def direct(offset, first, last):
    hits = []
    for v in range(first, last + 1):
        u, r = divmod(offset + v * SLOPE, SCALE)
        if r <= WIDTH + 1:
            hits.append((v, u, r))
        if r + v + 1 >= SCALE - 1:
            hits.append((v, u + 1, r - SCALE))
    return hits


def main():
    log_slope = base_two_cell(Fraction(41, 32), SLOPE)
    log_five = base_two_cell(Fraction(5, 4), OFFSET_FIVE)
    log_cap = base_two_cell(Fraction(100006, 100000), WIDTH)
    log_two_lower, _ = ln_interval(Fraction(2))
    tiny = Fraction(1, 2**761)
    # -ln(1-tiny) <= tiny/(1-tiny). Hence the negative side is shorter than 1/SCALE.
    require(SCALE * tiny / ((1 - tiny) * log_two_lower) < 1, "lower cap")
    require(DEFECT == 681816389768473172949526 and pow(P, -1, Q) == 2794,
            "basis authentication")
    rows = []
    for h, offset, first, hit in [(1, 0, 1, 1047649), (5, OFFSET_FIVE, 0, 806816)]:
        excluded, rows_before = staircase(offset, first, hit - 1)
        require(not excluded, "earlier signed-residue hit")
        found, _ = staircase(offset, first, hit)
        require(len(found) == 1 and found[0][0] == hit, "endpoint omission or duplication")
        require(found == direct(offset, first, hit), "short and direct traversals disagree")
        v, u, r = found[0]
        off_lo, off_hi = log_five if h == 5 else (0, 0)
        lower = off_lo + v * log_slope[0] - u * SCALE
        upper = off_hi + v * log_slope[1] - u * SCALE
        require(r < lower <= upper < r + v + 1, "endpoint rounding direction")
        require(0 < lower and upper < log_cap[0], "endpoint outside true relaxed window")
        rows.append(dict(h=h, first_tested=first, first_hit=hit, excluded=hit-first,
                         residue=r, normalization_power=5*v+(2 if h == 5 else 0)+u,
                         lattice_cases_before_first_hit=rows_before))

    # Place a synthetic residue at the exact wrap boundary. Changing guard=2 to
    # guard=1 would silently lose this point. Test the outside neighbor as well.
    v = 37
    critical_off = (-v - 2 - v * SLOPE) % SCALE
    require(len(staircase(critical_off, v, v)[0]) == 1, "wrap boundary missing")
    require(not staircase(critical_off, v, v, guard=1)[0], "wrong guard not detected")
    require(not staircase((critical_off - 1) % SCALE, v, v)[0], "wrap outer neighbor")
    cap_off = (WIDTH + 1 - v * SLOPE) % SCALE
    require(len(staircase(cap_off, v, v)[0]) == 1, "positive boundary missing")
    require(not staircase(cap_off, v, v, cap=WIDTH)[0], "wrong positive cutoff")
    require(not staircase((cap_off + 1) % SCALE, v, v)[0], "positive outer neighbor")
    require(staircase(0, 0, 0)[0] == [(0, 0, 0)], "h=1 zero exception")
    return dict(scale=SCALE, slope=SLOPE, offset_five=OFFSET_FIVE, width=WIDTH,
                basis=[P, Q], defect=DEFECT, inverse_mod_q=2794, intervals=rows,
                margin_controls=7, log_enclosure_method="160-term -log(1-y), rational")


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))

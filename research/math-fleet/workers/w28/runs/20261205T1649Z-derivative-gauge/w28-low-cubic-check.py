"""Finite exact checks of the distance bound and its boundary in the abstract model."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, prod
import json


def nonzero(condition, message):
    if not condition:
        raise ValueError(message)


def weighted_subfamilies(weights):
    ncoords = len(weights)
    nwords = 1 << ncoords
    universe = sum(weights)
    symbol_weight = [sum(w for i, w in enumerate(weights) if (word >> i) & 1)
                     for word in range(nwords)]
    pairs = [[symbol_weight[i ^ j] for j in range(nwords)] for i in range(nwords)]
    positive_bounds = 0
    families = 0
    for family in range(1, 1 << nwords):
        members = [i for i in range(nwords) if (family >> i) & 1]
        size = len(members)
        if size < 2:
            continue
        families += 1
        counts = [sum((m >> i) & 1 for m in members) for i in range(ncoords)]
        total_weight = sum(symbol_weight[m] for m in members)
        minimum_weight = min(symbol_weight[m] for m in members)
        unordered_distances = [pairs[i][j] for i, j in combinations(members, 2)]
        minimum_distance = min(unordered_distances)
        total_distance = 2*sum(unordered_distances)
        coordinate_form = 2*sum(w*t*(size-t) for w, t in zip(weights, counts))
        nonzero(total_distance == coordinate_form, "ordered distance identity")
        nonzero(universe*total_distance <= 2*total_weight*(size*universe-total_weight),
                "weighted Cauchy bound")
        if 2*minimum_weight >= universe:
            upper = 2*minimum_weight*(universe-minimum_weight)
            nonzero(universe*total_distance <= size**2*upper, "decreasing branch")
            denom = minimum_distance*universe-upper
            if denom > 0:
                positive_bounds += 1
                nonzero(size*denom <= minimum_distance*universe, "finite list")
    return {"families": families, "positive_finite_list_bounds": positive_bounds}


def profile_maximum(universe, floor):
    if floor > universe:
        return None
    if 2*floor >= universe:
        return 2*floor*(1-floor/universe)
    return universe/2


def thresholds():
    grid = 0
    for numerator in range(0, 32):
        v = Q(numerator, 64)
        r = 1-v
        for lower_num in range(numerator+1):
            lower = Q(lower_num, 64)
            d = max(1-2*v, lower)
            critical = 2*r*r/(2*r-d)
            nonzero(profile_maximum(critical, r) == d, "critical value")
            for delta in (Q(1, 10**5), Q(1, 10**6)):
                lo = profile_maximum(critical-delta, r)
                nonzero(lo is None or lo < d, "strict lower side")
                nonzero(profile_maximum(critical+delta, r) > d, "upper side")
            grid += 1
    # At v=1/2 the fine inequality no longer separates low supports. A separate
    # uniform multiplicity argument is needed before using a positive coarse bound.
    nonzero(1-2*Q(1,2) == 0, "endpoint")
    nonzero(2*(1-Q(1,4))**2 == Q(9,8), "example")
    nonzero(2*(1-Q(1,4)-Q(1,40))**2 > 1, "energy example")
    nonzero(Q(1,200) < Q(1,40)*Q(1,4), "log lower bound margin")
    return grid


def boundary_families():
    # Coordinate labels are all k-subsets of a set of size n. Word i contains
    # exactly the coordinates whose subset contains i. Count by binomials.
    rows = []
    for v, a in [(Q(0), Q(0)), (Q(1,4), Q(0)), (Q(2,5), Q(3,8))]:
        r = 1-v
        d = max(a, 1-2*v)
        universe = 2*r*r/(2*r-d)
        p = r/universe
        for multiple in (2, 3, 5):
            n = multiple*p.denominator
            k = int(n*p)
            weight = universe/comb(n, k)
            row_weight = comb(n-1, k-1)*weight
            distance = 2*comb(n-2, k-1)*weight
            nonzero(row_weight == r, "critical model weight")
            nonzero(distance == d*n/(n-1) and distance > d, "critical model separation")
            rows.append({"v": str(v), "a": str(a), "list_size": n})
    return rows


def euler_pairs():
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19)
    factors = []
    for code in range(1 << len(small_primes)):
        support = frozenset(p for i, p in enumerate(small_primes) if (code >> i) & 1)
        factors.append((support, Q(prod(p-1 for p in support), prod(support))))
    checked = 0
    for (first, r), (second, t) in combinations(factors, 2):
        common = first & second
        left, right = first-second, second-first
        g = Q(prod(p-1 for p in common), prod(common))
        cross_gcd = gcd(prod(p-1 for p in left), prod(p-1 for p in right))
        nonzero(abs(r-t)*prod(left | right) >= g*cross_gcd, "exact Euler separation")
        # Remove all factors outside a prescribed pool, including common rough factors.
        low = {2, 3, 5, 7}
        b, c = prod(first-low), prod(second-low)
        nonzero(abs(r-t)*b*c*prod((left | right) & low) >= g*cross_gcd,
                "rough-product penalty")
        checked += 1
    return checked


if __name__ == "__main__":
    print(json.dumps({
        "integer_weight_tests": {str(ws): weighted_subfamilies(ws)
                                 for ws in [(1,1,1,1), (1,2,3,5)]},
        "rational_threshold_parameter_pairs": thresholds(),
        "boundary_examples": boundary_families(),
        "exact_euler_ratio_pairs": euler_pairs(),
    }, indent=2))

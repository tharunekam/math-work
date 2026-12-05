"""Independently check the packet implications on every coloring of five and six points."""

from functools import reduce
from itertools import combinations
import json
import operator


def truth_column(variable, assignments):
    """Bit j records that variable's truth value in the binary assignment j."""
    width = 1 << variable
    bits = ((1 << width) - 1) << width
    length = 2 * width
    while length < assignments:
        bits |= bits << length
        length *= 2
    return bits


def check(n):
    triples = list(combinations(range(n), 3))
    count = 1 << len(triples)
    universe = (1 << count) - 1
    columns = {t: truth_column(i, count) for i, t in enumerate(triples)}
    valid = universe
    for quad in combinations(range(n), 4):
        a, b, c, d = (columns[t] for t in combinations(quad, 3))
        ab, bc, cd = (universe ^ (x ^ y) for x, y in [(a, b), (b, c), (c, d)])
        statement = (ab & bc) | (ab & cd) | (bc & cd)
        alternating = 0
        for x, y, z in combinations((a, b, c, d), 3):
            alternating |= (x ^ y) & (y ^ z)
        assert statement == (universe ^ alternating)
        valid &= statement
    consecutive = [columns[i, i+1, i+2] for i in range(n-2)]
    for color in (False, True):
        mask = lambda bits: bits if color else universe ^ bits
        chain = reduce(operator.and_, map(mask, consecutive))
        monochromatic = reduce(operator.and_, map(mask, columns.values()))
        assert valid & (chain ^ monochromatic) == 0
    return {"points": n, "triple_colorings": count, "satisfy_all_packets": valid.bit_count(),
            "packet_cnf_mismatches": 0, "chain_vs_monochromatic_mismatches_both_colors": 0}


if __name__ == "__main__":
    print(json.dumps([check(n) for n in (4, 5, 6)], indent=2))

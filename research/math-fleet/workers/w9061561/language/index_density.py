"""Count distinct local triangular output indices for the registered suffix language."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path

from joint_density import decimal_bound
from verify_language import advance, transitions


def counts(precision, mixing):
    """Weight every accepted residue by its exact number of triangular-index lifts."""
    if precision < 2 or precision % 2 or mixing < 0:
        raise ValueError("An even precision at least 2 and nonnegative mixing are required")
    edges = transitions()
    final = [int(bool(s & 27)) for s in range(32)]
    final_mask = sum(bit << s for s, bit in enumerate(final))

    @lru_cache(None)
    def prepend(mask, digit):
        return sum(((mask >> edges[s][digit]) & 1) << s for s in range(32))

    def tally(multiset):
        return [sum(m for mask, m in multiset.items() if mask >> s & 1) for s in range(32)]

    stable = [0] * 32
    denominator = final[:]
    unresolved = [(1, final_mask)]
    table = []
    for width in range(1, precision+1):
        place = width-1
        resolved = Counter()
        remaining = Counter()
        children = []
        for quotient, mask in unresolved:
            for digit in range(10):
                lifted = quotient + 8 * (1 << place) * digit
                unit = lifted % 5
                child = prepend(mask, digit)
                if unit == 0:
                    children.append((lifted // 5, child))
                    remaining[child] += 1
                elif place % 2 == 0 and unit in (1, 4):
                    resolved[child] += 2 * 5 ** (place//2)
        assert len(children) == 2 ** width
        unresolved = children
        stable = [v+r for v,r in zip(advance(edges,stable),tally(resolved))]
        singular_count = tally(remaining)
        denominator = advance(edges,denominator)
        table.append({'digits':width,'admissible_output_residues':denominator[31],
                      'admissible_even_index_classes':stable[31]+singular_count[31]*5**(width//2)})
    boundary = [[s,stable[s],singular_count[s]] for s in range(32)]

    # M^r b >= gamma*alpha^(r-d)*v for r >= d. The rational lower
    # Collatz bound for v works coordinate by coordinate at every level.
    v = final[:]
    for _ in range(120):
        v = advance(edges,v)
    alpha = Fraction(8952454197616700,10**15)
    av = advance(edges,v)
    assert all(av[s] > alpha*v[s] > 0 for s in range(1,32))
    lower_count = min(Fraction(denominator[s],v[s]) for s in range(1,32))*min(v[1:])
    ratio = 20 / alpha**2
    assert ratio < 1
    # Every deeper singular tail extends one of the reachable d-digit tails.
    unresolved_fraction = Fraction(singular_count[31]*5**(precision//2),1)/lower_count
    allowance = unresolved_fraction * (1 + 2/(1-ratio))
    for _ in range(mixing):
        stable = advance(edges,stable)
        denominator = advance(edges,denominator)
    lo = min(Fraction(stable[s],denominator[s]) for s in range(1,32))
    hi = max(Fraction(stable[s],denominator[s]) for s in range(1,32)) + allowance
    return {'precision':precision,'mixing':mixing,'every_length_at_least':precision+mixing,
            'uniform_lower':decimal_bound(lo,18),'uniform_upper':decimal_bound(hi,18,True),
            'tail_allowance_upper':decimal_bound(allowance,18,True),
            'exact_endpoints':[[str(x.numerator),str(x.denominator)] for x in (lo,hi)],
            'state_counts_at_precision':boundary,'table':table}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--precision',type=int,default=18)
    parser.add_argument('--mixing',type=int,default=160)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    result=counts(args.precision,args.mixing)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['uniform_lower'],result['uniform_upper'],result['tail_allowance_upper'])

"""Count restricted offsets by exact integer enumeration at moderate dyadic cutoffs."""
from collections import Counter
import json


def squares(base, limit):
    terms = []
    odd = 1
    while odd <= limit:
        value = odd
        while value <= limit:
            terms.append(value)
            value *= 4
        odd *= base
    return terms


def census(bits):
    limit = 1 << bits
    totals = Counter()
    offsets = set()
    ys = sorted(squares(25, limit))
    for x in squares(9, limit):
        for y in ys:
            if x + y > limit:
                break
            offsets.add(x+y)
            totals[(x+y)%8] += 1
    by_class = Counter(s%8 for s in offsets)
    good = {0,1,2,4,5}
    return {
        'Y': limit,
        'by_input_mod8': {
            r: {
                'distinct': sum(count for s,count in by_class.items() if (r-s)%8 in good),
                'ordered': sum(count for s,count in totals.items() if (r-s)%8 in good),
            } for r in (1,2,3,5,6,7)
        },
    }


if __name__ == '__main__':
    print(json.dumps([census(k) for k in (16,32,48,64)], indent=2))

"""Exhaust all improved depth-16 rows sharing a 12-element seed with a listed witness."""
from itertools import combinations, combinations_with_replacement
from hashlib import sha256
import json
from pathlib import Path
import time

NUMERATOR, DENOMINATOR = 2482, 3375
TARGET_LENGTH = 16
SEED_LENGTH = 12
SOURCES = (
    (0,4,7,22,68,81,179,291,438,555,962,1210,1600,1799,2482,3004),
    (0,4,5,23,44,77,147,233,365,563,732,1184,1502,2029,2498,3031),
    (0,4,5,23,44,55,169,261,505,639,893,1334,1660,2074,2393,3175),
    (0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566),
    (0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074),
    (0,1,14,32,69,108,210,306,366,524,805,1044,1374,1729,2174),
    (0,4,7,22,68,134,172,338,416,537,697,1086,1403,1686,2125),
)

def triple_mask(points):
    sums = [a+b+c for a,b,c in combinations_with_replacement(points, 3)]
    if len(sums) != len(set(sums)):
        raise ValueError('initial row has a collision')
    mask = 0
    for value in sums:
        mask |= 1 << value
    return mask

def insertions(points, triples, floor, cap):
    pairs = [a+b for a,b in combinations_with_replacement(points, 2)]
    forbidden = 0
    for pair in pairs:
        forbidden |= triples >> pair
    for a in points:
        forbidden |= 1 << a
    choices = ((1 << (cap+1))-1) & ~forbidden & ~((1 << floor)-1)
    while choices:
        low_bit = choices & -choices
        x = low_bit.bit_length()-1
        choices ^= low_bit
        if (triples >> (3*x)) & 1 or any((triples >> (2*x+a)) & 1 for a in points):
            continue
        yield x, pairs

def with_inserted(triples, points, pairs, x):
    for pair in pairs:
        triples |= 1 << (x+pair)
    for a in points:
        triples |= 1 << (2*x+a)
    return triples | (1 << (3*x))

def could_fit(points, missing):
    # Each of the missing new elements can precede any given old position.
    return all(DENOMINATOR*a < NUMERATOR*(i+missing)**3 for i,a in enumerate(points, 1))

def main():
    start = time.monotonic()
    for row in SOURCES:
        triple_mask(row)
    seeds = {seed for row in SOURCES for seed in combinations(row,SEED_LENGTH) if seed[0] == 0}
    counts = [0]*(TARGET_LENGTH-SEED_LENGTH+1)
    cap = (NUMERATOR*TARGET_LENGTH**3-1)//DENOMINATOR
    def explore(points, triples, floor):
        counts[len(points)-SEED_LENGTH] += 1
        missing = TARGET_LENGTH-len(points)
        if not could_fit(points, missing):
            return
        if missing == 0:
            if triple_mask(points) != triples:
                raise ValueError('terminal triple-mask disagreement')
            raise ValueError(f'strictly improved completion found: {points!r}')
        for x, pairs in insertions(points, triples, floor, cap):
            next_points = tuple(sorted((*points, x)))
            if missing == 1 and not could_fit(next_points, 0):
                continue
            explore(next_points, with_inserted(triples,points,pairs,x), x+1)
    for seed in sorted(seeds):
        explore(seed, triple_mask(seed), 1)
    print(json.dumps({
        'scope':'strictly improved 16-point rows containing an enumerated 12-element seed',
        'command':'python verify_depth16_neighborhood.py',
        'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
        'strict_price':f'{NUMERATOR}/{DENOMINATOR}',
        'sources':SOURCES,
        'distinct_seed_count':len(seeds),
        'visited_by_inserted_count':counts,
        'improved_completions':0,
        'wall_seconds':round(time.monotonic()-start,3),
    },indent=2))

if __name__ == '__main__':
    main()

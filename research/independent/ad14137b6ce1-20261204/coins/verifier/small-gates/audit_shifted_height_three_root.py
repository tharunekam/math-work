"""Independent event-sweep replay of the fixed all-shift height-three rows."""
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
COINS = HERE.parents[1]

def union_length(intervals):
    total = 0
    left = right = None
    for a, b in sorted(intervals):
        if a > b:
            continue
        if left is None:
            left, right = a, b
        elif a <= right + 1:
            right = max(right, b)
        else:
            total += right - left + 1
            left, right = a, b
    if left is not None:
        total += right - left + 1
    return total

def independent_histogram(s, W, d):
    powers = [2**i for i in range(s + 1)]
    residuals = {0, *powers}
    residuals.update(a+b for a, b in combinations_with_replacement(powers, 2))
    events = defaultdict(int)
    for e in residuals:
        events[e-W+1] += 1
        events[e+1] -= 1
    points = sorted(events)
    pieces = []
    count = 0
    for a, end in zip(points, points[1:]):
        count += events[a]
        if count and a < end:
            pieces.append((a, end-1, count))
    count += events[points[-1]]
    assert count == 0
    top = max(c for _, _, c in pieces)
    # A bin hits a weight-at-least-j segment [a,b] precisely at starts
    # in [a-d+1,b]. Merge the expanded pieces directly; no gap formula.
    levels = [union_length((a-d+1, b) for a,b,c in pieces if c >= j)
              for j in range(1, top+1)] + [0]
    histogram = {j+1: levels[j]-levels[j+1] for j in range(top)
                 if levels[j] != levels[j+1]}
    small = {0, *powers[:-1]}
    small.update(a+b for a,b in combinations(powers[:-1], 2))
    forbidden = {abs(a-b) for a in small for b in small if a != b}
    pairs = 2*sum(d-g for g in range(1,d) if g not in forbidden)
    return len(residuals), histogram, pairs

def main():
    source = HERE/'shifted-height-three-receipt.json'
    receipt = json.loads(source.read_text())
    outputs = []
    for dimension, row in sorted(receipt['rows'].items(), key=lambda p:int(p[0])):
        s = int(dimension)
        size, histogram, pairs = independent_histogram(s,row['W'],row['d'])
        assert size == row['low_masks']
        assert pairs == row['pair_budget']
        value = row['p'] * pairs
        for weight, multiplicity in histogram.items():
            a = row['m'] * weight
            k = (a+row['p']-1)//row['p']
            value += multiplicity*(a*k-row['p']*k*(k-1)//2)
        denominator = row['m']*row['d']
        assert value == row['numerator'] and denominator == row['denominator']
        assert value < denominator*row['W']
        outputs.append({'s':s,'numerator':value,'denominator':denominator,
                        'strict_margin':denominator*row['W']-value})
    old_path = COINS/'archive/resume-basis/height3-exact-rooms.json'
    old = {int(k):Fraction(v) for k,v in json.loads(old_path.read_text())['room'].items()}
    new = dict(old)
    for s in range(26,16,-1):
        new[s] = new[s+1]+Fraction(receipt['rows'][str(s)]['W']+2,2**s)
    for s in range(16,6,-1):
        new[s] = old[s]-old[s+1]+new[s+1]
    for s in old:
        assert new[s] <= old[s]
        assert new[s] == Fraction(receipt['suffixes'][str(s)]['revised'])
        assert old[s] == Fraction(receipt['suffixes'][str(s)]['archived'])
    result = {'scope':'independent event-sweep and exact-suffix audit; not a Lean root verdict',
              'accepted':True,'rows':outputs,'suffixes_compared':len(old),
              'room_at_7':str(new[7]),'room_at_17':str(new[17]),
              'source_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
              'receipt_sha256':sha256(source.read_bytes()).hexdigest(),
              'archived_rooms_sha256':sha256(old_path.read_bytes()).hexdigest()}
    out = HERE/'shifted-height-three-root-audit.json'
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__ == '__main__':
    main()

"""Independent clique and event-sweep replay of the frozen gap-price rows.

This does not call the author's pattern generator, forbidden-gap builder,
histogram formula, or price verifier. It checks mathematical certificates,
not a Lean root verdict.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

from audit_shifted_height_three_root import independent_histogram

HERE = Path(__file__).resolve().parent
COINS = HERE.parents[1]


def enumerate_relative_cliques(s, d, prices):
    powers = [1 << e for e in range(s)]
    masks = {0, *powers, *(a+b for a,b in combinations(powers, 2))}
    forbidden = {a-b for a in masks for b in masks if a>b}
    allowed = set(range(1,d))-forbidden
    assert set(prices) <= allowed and all(v>=0 for v in prices.values())
    # Every translated pattern contains zero. Edges encode allowed gaps.
    neighbors = {a: {b for b in range(a+1,d) if b-a in allowed}
                 for a in range(d)}
    level = [(0,)]
    counts, minima = {}, {}
    while level:
        size = len(level[0])
        assert all(len(t)==size for t in level)
        counts[size] = len(level)
        minima[size] = min(sum(prices.get(b-a,0)
                              for a,b in combinations(t,2)) for t in level)
        following = []
        for points in level:
            candidates = set(range(points[-1]+1,d))
            for a in points:
                candidates &= neighbors[a]
            for b in sorted(candidates):
                trial = points+(b,)
                mult = Counter(y-x for x,y in combinations(trial,2))
                if max(mult.values()) <= 2:
                    following.append(trial)
        assert len(following)==len(set(following))
        level = following
    return counts, minima


def main():
    choices_path = HERE/'geometry-height-three-prices.json'
    reference_path = HERE/'geometry-height-three-receipt.json'
    choices = json.loads(choices_path.read_text())
    reference = json.loads(reference_path.read_text())
    output = []
    for ss, choice in sorted(choices.items(), key=lambda p:int(p[0])):
        s = int(ss)
        W,d,m = (choice[key] for key in ('width','diameter','scale'))
        prices = {int(g):v for g,v in choice['prices'].items()}
        counts,minima = enumerate_relative_cliques(s,d,prices)
        _, histogram, _ = independent_histogram(s,W,d)
        pair_charge = sum(2*(d-g)*p for g,p in prices.items())
        bin_charge = sum(n*max([0]+[m*b*k-f for k,f in minima.items()])
                         for b,n in histogram.items())
        numerator = pair_charge+bin_charge
        denominator = m*d
        assert numerator < denominator*W
        row = reference['rows'][ss]
        assert counts == {int(k):v for k,v in row['patterns'].items()}
        assert minima == {int(k):v for k,v in row['minimum_price'].items()}
        assert numerator==row['numerator'] and denominator==row['denominator']
        assert pair_charge==row['pair_cost'] and bin_charge==row['bin_cost']
        output.append(dict(s=s,patterns=counts,minimum_price=minima,
                           numerator=numerator,denominator=denominator,
                           strict_margin=denominator*W-numerator))
    previous = json.loads((HERE/'shifted-height-three-receipt.json').read_text())
    new = {int(s):Fraction(row['revised']) for s,row in previous['suffixes'].items()}
    old = {int(s):Fraction(row['archived']) for s,row in previous['suffixes'].items()}
    for s in range(19,15,-1):
        new[s]=new[s+1]+Fraction(choices[str(s)]['width']+2,1<<s)
    for s in range(15,6,-1):
        new[s]=new[s+1]+old[s]-old[s+1]
    assert all(new[s]<=old[s] for s in old)
    assert all(new[int(s)]==Fraction(row['revised'])
               for s,row in reference['suffixes'].items())
    result = dict(scope='independent relative-clique and event-sweep certificate audit',
                  root_verdict=None,accepted=True,rows=output,
                  suffixes_compared=len(old),room_at_7=str(new[7]),room_at_16=str(new[16]),
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  choices_sha256=sha256(choices_path.read_bytes()).hexdigest(),
                  reference_sha256=sha256(reference_path.read_bytes()).hexdigest())
    (HERE/'geometry-height-three-root-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()

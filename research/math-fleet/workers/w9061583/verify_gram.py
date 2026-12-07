"""Verify the finite H4 obstruction from integer data only. Python 3 standard library."""
import json
from pathlib import Path

def allowed(s, r):
    return (0 <= r <= 7 and (s > 328 or r > 0)
            and (s % 2 == 0 or r % 2 == 0)
            and r <= s+1 and r <= 657-s
            and (s != 0 or r == 1) and (s != 1 or r == 2)
            and (s != 2 or r % 2 == 1))

def verify(path):
    data = json.loads(Path(path).read_text())
    W, L, features = data["difference"], data["sum"], data["features"]
    assert len(W) == len(features) == 329 and len(L) == 657
    assert all(len(row) == 16 for row in features)
    assert all(type(v) is int for row in [W,L,*features] for v in row)
    scale, offset, v, w, slack = 10000, 101900, 28770, -37740, 8

    pairs = 0
    for a, row in enumerate(features):
        for b in range(a+1):
            dot = sum(x*y for x,y in zip(row,features[b]))
            assert dot <= scale*(W[a-b]-offset-L[a+b]+slack)
            pairs += 1
    charges = []
    for z in W[1:]:
        j = max(0,(z+scale)//(2*scale))
        assert (2*j-1)*scale <= z <= (2*j+1)*scale
        charges.append(z*j-scale*j*j)
    biases = [min(scale*(6*r+7*(r%2)-r*r) + (z-v)*r-w*(r%2)
                  for r in range(8) if allowed(s,r))
              for s,z in enumerate(L)]
    cc, bb = sum(charges), sum(biases)
    assert (cc,bb,W[0]) == (74990435,-67101773,212850)
    first = offset+v-5*scale-slack
    linear = w-W[0]-7*scale
    const = bb-2*cc
    assert first > 0 and 108*first+linear > 0
    margin = first*54**2 + linear*54 + const
    assert pairs == 54285 and margin == 815889
    return dict(unordered_pairs=pairs,features=16,finite_margin=margin,scale=scale)

if __name__ == "__main__":
    print(json.dumps(verify(Path(__file__).with_name("integer-gram.json")), sort_keys=True))

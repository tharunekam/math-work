import itertools
import json
from pathlib import Path

PRIMES = [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

def inspect_certificate(fixed_residues, weights):
    prefix = len(fixed_residues)
    fixed = dict(zip(PRIMES[:prefix], fixed_residues))
    assert prefix in [3,4] and all(0 <= r < p for p,r in fixed.items())
    holes = [i for i in range(1,96) if all(i % p != r for p,r in fixed.items())]
    assert len(weights) == len(holes) and all(type(w) is int and w >= 0 for w in weights)
    points = [(i,w) for i,w in zip(holes,weights) if w > 0]
    capacities = []
    for p in PRIMES[prefix:]:
        occupied = [0]*p
        for i,w in points:
            occupied[i % p] += w
        capacities.append((p,max(occupied)))
    assert sum(b for p,b in capacities) < sum(w for i,w in points)
    return points, list(fixed.items()), capacities

if __name__ == '__main__':
    rows = json.loads(Path(__file__).with_name('weighted-73.json').read_bytes())
    certificates = {}
    for residues,weights in rows:
        key = tuple(residues)
        assert key not in certificates
        certificates[key] = inspect_certificate(residues,weights)
    branch_count = 0
    for assignment in itertools.product(range(3),range(5),range(7),range(11)):
        assert (assignment in certificates) != (assignment[:3] in certificates)
        branch_count += 1
    assert len(certificates) == 125 and branch_count == 1155
    print(json.dumps({'certificates':len(certificates),'covered_small_prime_assignments':branch_count,
                      'positive_points':sum(len(ps) for ps,_,_ in certificates.values()),
                      'minimum_slack':min(sum(w for _,w in ps)-sum(c for _,c in caps)
                                          for ps,_,caps in certificates.values())},sort_keys=True))

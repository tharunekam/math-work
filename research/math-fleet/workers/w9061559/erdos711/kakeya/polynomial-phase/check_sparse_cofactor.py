import itertools
import json
import math
import random
from collections import defaultdict, Counter
from fractions import Fraction

rng = random.Random(7119061559)
counts = Counter()
polys = ((-1, 0, 1), (0, -2, 1), (0, 1))

def value(label, t):
    return sum(c * t**i for i, c in enumerate(polys[label]))

def subsets(seq):
    for j in range(1, len(seq) + 1):
        yield from itertools.combinations(seq, j)

def matching(rows):
    owner = {}
    def augment(i, seen):
        for x in sorted(rows[i]):
            if x in seen:
                continue
            seen.add(x)
            if x not in owner or augment(owner[x], seen):
                owner[x] = i
                return True
        return False
    return all(augment(i, set()) for i in range(len(rows)))

def audit(spec, k, origin):
    assert len({q*b for label,q,b,a in spec}) == len(spec)
    rows = [{origin+a+q*b*j for j in range(k)} for label,q,b,a in spec]
    groups = defaultdict(list)
    for i, (label,q,b,a) in enumerate(spec):
        assert value(label,a) % q == 0
        groups[label,q].append(i)
        for x in rows[i]:
            assert value(label,x-origin) % q == 0
            counts['congruences'] += 1
    universe = set().union(*rows)
    D = max(1, max(sum(value(l,x-origin) != 0 and value(l,x-origin)%q == 0
                       for l,q in groups) for x in universe))
    r = max(len(polys[l])-1 for l,q in groups)
    counts['families'] += 1
    counts['rows'] += len(rows)
    counts['overlap_sites'] += len(universe)
    quota = True
    elementary = True
    for (label,q), ids in groups.items():
        bset = [spec[i][2] for i in ids]
        R = len(bset)
        T = max(sum((Fraction(math.gcd(a,b),max(a,b)) for b in bset if a != b), Fraction(0)) for a in bset)
        elementary &= k*k >= (D+r)*(k+R-1+(k-1)*T)
        for i,j in itertools.combinations(ids,2):
            a,b = spec[i][2],spec[j][2]
            assert len(rows[i]&rows[j])*max(a,b) <= max(a,b)+(k-1)*math.gcd(a,b)
            counts['pair_bounds'] += 1
        for sub in subsets(ids):
            union = set().union(*(rows[i] for i in sub))
            split = defaultdict(list)
            for i in sub:
                split[spec[i][3]%q].append(i)
            if len(split)>1:
                counts['mixed_residue_subsets'] += 1
            total = 0
            for residue, js in split.items():
                norm = {(x-origin-residue)//q for i in js for x in rows[i]}
                assert all((x-origin-residue)%q==0 for i in js for x in rows[i])
                assert len(norm) == len(set().union(*(rows[i] for i in js)))
                assert len(js)*k*k <= len(norm)*(k+R-1+(k-1)*T)
                total += len(norm)
                counts['normalized_subsets'] += 1
                quota &= len(norm) >= (D+r)*len(js)
            assert total == len(union)
            good = {x for x in union if value(label,x-origin) != 0}
            assert len(union)-len(good) <= r
            counts['group_subsets'] += 1
            counts['deleted_root_sites'] += len(union)-len(good)
    if elementary:
        assert quota
        counts['elementary_certificates'] += 1
    if quota:
        goodrows = [{x for x in row if value(spec[i][0],x-origin) != 0} for i,row in enumerate(rows)]
        assert matching(goodrows)
        counts['quota_certificates'] += 1
        counts['shorter_than_row_count'] += k < len(rows)
        for sub in subsets(range(len(rows))) if len(rows)<=10 else [tuple(range(len(rows)))]:
            union = set().union(*(goodrows[i] for i in sub))
            assert len(union)>=len(sub)
            counts['hall_checks'] += 1
    elif not matching(rows):
        counts['uncertified_deficient'] += 1

for t in range(360):
    spec=[]
    used=set()
    for _ in range(rng.randint(6,15)):
        for trial in range(100):
            label=rng.randrange(len(polys));q=rng.choice((1,2,3,5,7,11));b=rng.randint(1,12)
            if q*b in used or sum((l,z)==(label,q) for l,z,_,_ in spec)>=6:
                continue
            roots=[a for a in range(q) if value(label,a)%q==0]
            if not roots:
                continue
            a=rng.choice(roots)+q*rng.randint(-3,3)
            spec.append((label,q,b,a));used.add(q*b);break
    audit(spec,rng.choice((1,2,4,7,12,24,40)),(-1 if t%2 else 1)*10**25)
# One component-compatible polynomial, one factor, both roots modulo 5.
audit([(0,5,b,1 if b%2 else -1) for b in range(1,7)],12,0)
# Deficient singleton rows: failure of quota is expected, not a theorem failure.
audit([(2,1,1,0),(2,1,2,0)],1,0)
assert counts['quota_certificates']>0 and counts['mixed_residue_subsets']>0
assert counts['uncertified_deficient']>0 and counts['elementary_certificates']>0
counts['failures']=0
print(json.dumps(dict(sorted(counts.items())),indent=2))

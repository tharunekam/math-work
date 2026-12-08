import itertools as it
import json
import math
import random
from collections import Counter

rng = random.Random(7119061559)
counts = Counter()

def digits(x, bases):
    out = []
    for b in bases:
        x, y = divmod(x, b)
        out.append(y)
    return tuple(out + [x])

def image(x, bases, p):
    return tuple(y % p for y in digits(x, bases))

def audit_family(p, bases, rows, exhaustive):
    h = len(bases)
    weights = [1]
    for b in bases:
        weights.append(weights[-1] * b)
    W = weights[-1]
    ds = [a * W + sum(v[i] * weights[i] for i in range(h)) for a, v, x in rows]
    assert len(set(ds)) == len(ds) and min(ds) > 0
    A = {x + j*d for (_, _, x), d in zip(rows, ds) for j in range(p)}
    norm = [tuple(vv * pow(a, -1, p) % p for vv in v) for a, v, _ in rows]
    mu = max(Counter(norm).values())
    expected = [math.prod(b - (p-1)*abs(vv) for b, vv in zip(bases, v)) for _, v, _ in rows]
    seen = [0] * len(rows)
    best = 0
    for t in (range(W) if exhaustive else [rng.randrange(W) for _ in range(40)]):
        S = {image(x+t, bases, p) for x in A}
        good = []
        for i, ((a, v, x), d) in enumerate(zip(rows, ds)):
            start = digits(x+t, bases)
            endpoint = digits(x+t+(p-1)*d, bases)
            predicted = all(0 <= y+(p-1)*vv < b for y, vv, b in zip(start, v, bases))
            actual = endpoint == tuple(start[j]+(p-1)*v[j] for j in range(h)) + (start[-1]+(p-1)*a,)
            assert predicted == actual
            counts['signed_endpoint_checks'] += 1
            if not predicted:
                continue
            seen[i] += 1
            good.append(norm[i])
            first = image(x+t, bases, p)
            step = tuple(v) + (a,)
            line = {tuple((u+j*w)%p for u,w in zip(first,step)) for j in range(p)}
            assert len(line) == p and line <= S
            for j in range(p):
                assert digits(x+t+j*d, bases) == tuple(start[i]+j*v[i] for i in range(h))+(start[-1]+j*a,)
                counts['full_digit_checks'] += 1
            counts['full_field_lines'] += 1
        assert len(set(good))*mu >= len(good)
        counts['projective_multiplicity_checks'] += 1
        best = max(best, len(good))
        if good:
            V = set(good)
            T = (p**h + len(V)-1)//len(V)
            N = math.comb((p-1)//2+h+1,h+1)
            assert len(S)*T >= N
            counts['field_cardinality_checks'] += 1
    if exhaustive:
        assert seen == expected
        assert best*W >= sum(expected)
        assert len(A)*2**(h+2)*math.factorial(h+1)*mu*W >= p*sum(expected)
        counts['exact_probability_rows'] += len(rows)
        counts['expectation_checks'] += 1
    counts['families'] += 1
    if any(x < 0 for _,_,x in rows):
        counts['negative_start_families'] += 1
    if mu > 1:
        counts['collision_families'] += 1

def make_rows(p, bases, amount, span):
    h = len(bases)
    W = math.prod(bases)
    out = {}
    while len(out) < amount:
        a = rng.choice([a for a in range(1, 6) if a%p])
        v = tuple(rng.randint(-min(span,(b-1)//(p-1)), min(span,(b-1)//(p-1))) for b in bases)
        d = a*W + sum(v[i]*math.prod(bases[:i]) for i in range(h))
        if d > 0:
            x = rng.randrange(-10**32,10**32)
            out[d] = (a,v,x)
    return list(out.values())

for p,h,b in [(2,1,4),(3,1,7),(3,2,7),(5,2,11),(3,3,5)]:
    for _ in range(12):
        bases = tuple(b+rng.randrange(3) for _ in range(h))
        audit_family(p,bases,make_rows(p,bases,8,3),True)
for p,h,b in [(7,3,31),(11,4,53),(13,5,73),(37,2,151)]:
    for _ in range(8):
        bases = (b,)*h
        audit_family(p,bases,make_rows(p,bases,20,8),False)
# Directly check shear covering via greedy averaging, with no randomness in the choices.
for p,h in [(2,1),(3,2),(5,2),(7,2),(3,3)]:
    universe = list(it.product(range(p),repeat=h))
    for _ in range(30):
        V = rng.sample(universe,rng.randint(1,len(universe)))
        translates = [{tuple((a+b)%p for a,b in zip(v,w)) for v in V} for w in universe]
        covered = set()
        T = (len(universe)+len(V)-1)//len(V)
        for _ in range(T):
            old = len(covered)
            best = max(translates,key=lambda s:len(s-covered))
            assert (len(best-covered))*len(universe) >= (len(universe)-old)*len(V)
            covered |= best
            counts['shear_average_checks'] += 1
        assert 2*len(covered)>len(universe)
        counts['shear_cover_checks'] += 1
# A carry control: actual digit path is not the formal digit path.
assert digits(4+7,(5,)) != tuple(a+b for a,b in zip(digits(4,(5,)),(2,1)))
counts['negative_controls'] += 1
counts['failures'] = 0
print(json.dumps(dict(counts),sort_keys=True,indent=2))

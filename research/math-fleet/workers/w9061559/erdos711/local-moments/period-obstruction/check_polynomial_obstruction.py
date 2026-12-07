"""Exact finite verification for the centered polynomial Hall obstruction (Python 3.9+)."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
import json


def value(f, x):
    result = 0
    for coefficient in reversed(f):
        result = result*x + coefficient
    return result


def threshold(k):
    n = 1
    while True:
        pairs = sum(n % d == 0 for d in range(1, isqrt(n)+1))
        if 2*pairs - (isqrt(n)**2 == n) >= k:
            return n
        n += 1


def hits(m, H, rows):
    slots = defaultdict(set)
    for d in rows:
        for j in range(1 + (-m-1) % d, H+1, d):
            slots[j].add(d)
    return slots


def verify(m, H, rows, slots, c, r, f):
    """Distinct row factors certify the tau bound without factoring a large integer."""
    b = H // max(rows)
    assert len(set(rows)) == len(rows) > len(slots)
    assert any(f) and len(f) <= r+1 and 0 <= r < b
    assert value(f, -c) % lcm(*rows) == 0
    roots = surviving = best = 0
    for j, divisors in slots.items():
        v = value(f, m+j-c)
        assert all((m+j) % d == 0 and v % d == 0 for d in divisors)
        if v == 0:
            roots += 1
            continue
        surviving += len(divisors)
        best = max(best, len(divisors))
        if len(divisors) >= b-r+1:
            assert abs(v) >= threshold(b-r+1)
    assert roots <= r and surviving >= (b-r)*len(rows) and best >= b-r+1
    return roots


def boxes(m, H, rows, slots, c, r):
    P = lcm(*rows)
    T = threshold(H//max(rows)-r+1)
    radius = max(abs(m+1-c), abs(m+H-c))
    count = 0
    collisions = 0
    for B in product(range(3), repeat=r+1):
        diameter = sum(bound*radius**i for i, bound in enumerate(B))
        buckets = defaultdict(list)
        for f in product(*(range(bound+1) for bound in B)):
            buckets[value(f, -c) % P].append(f)
        if diameter < T:
            assert all(len(bucket) == 1 for bucket in buckets.values())
            assert prod(bound+1 for bound in B) <= P
            count += 1
        for bucket in buckets.values():
            for f, g in combinations(bucket, 2):
                verify(m, H, rows, slots, c, r, tuple(a-z for a,z in zip(f,g)))
                assert diameter >= T
                collisions += 1
    # Guarantee at least one collision test for each permissible degree without
    # enumerating an enormous box: compare its two corners 0 and F.
    f = (P,) if r == 0 else ((-pow(-c, r, P)) % P,) + (0,)*(r-1) + (1,)
    assert value(f, -c) % P == 0
    verify(m, H, rows, slots, c, r, f)
    assert sum(a*radius**i for i,a in enumerate(f)) >= T
    return count, collisions+1


def three_layers():
    # t=x+3y+9z, initial offset 1+stride*(106-3y-18z). In layer j the
    # variables with distinct surviving coefficients are (y,z),(x,z),(x,y).
    stride, base = 510510, 54114107
    rows, first = [], []
    for z, y, x in product(range(4), range(3), range(3)):
        rows.append(base + stride*(x+3*y+9*z))
        first.append(1 + stride*(106-3*y-18*z))
    assert all(gcd(d,e) == 1 for d,e in combinations(rows,2))
    P = prod(rows)
    m = sum(-u*(P//d)*pow(P//d,-1,d) for d,u in zip(rows,first)) % P
    H = 3*max(rows)
    assert all(1 <= u <= d and (m+u) % d == 0 and u+2*d <= H < u+3*d
               for d,u in zip(rows,first))
    layers = [{u+j*d for d,u in zip(rows,first)} for j in range(3)]
    assert [len(L) for L in layers] == [12,12,9] and len(set.union(*layers)) == 33
    return m,H,rows


def run_case(m, H, rows, small=False):
    slots = hits(m,H,rows)
    P,b = lcm(*rows),H//max(rows)
    assert b >= 1 and len(slots) < len(rows)
    counts = Counter()
    strict_boxes = collisions = 0
    for c in sorted({m,m+1,m+(H+1)//2,m+H+1}):
        for r in range(min(3,b)):
            polynomials = [(P,),(-P,)]
            if r >= 1:
                polynomials.extend([(c,1),(-c,-1)])
            if r >= 2:
                polynomials.append((c*c,2*c,1))
            for k in range(1,min(r,len(slots))+1):
                for roots in combinations(sorted(slots)[:5],k):
                    u = [m+j-c for j in roots]
                    f = (-u[0],1) if k == 1 else (u[0]*u[1],-sum(u),1)
                    scale = P//gcd(P,value(f,-c))
                    polynomials.extend(tuple(s*scale*a for a in f) for s in (1,-1))
            for f in polynomials:
                roots = verify(m,H,rows,slots,c,r,f)
                counts[f"r{r}_roots{roots}"] += 1
            if not small:
                ok, coll = boxes(m,H,rows,slots,c,r)
                strict_boxes += ok
                collisions += coll
    return dict(m=m,width=H,rows=len(rows),largest_row=max(rows),neighbors=len(slots),
                b=b,thresholds=[threshold(b-r+1) for r in range(min(b,3))],
                polynomials=dict(counts),strict_boxes=strict_boxes,collisions=collisions)


def main():
    six = (20,21,22,23,24,26)
    cases = dict(prime_59=(4263986560,110,(37,41,43,47,53,59)),
                 six_rows_26=(2295680,59,six),
                 six_rows_26_dilated=(3*2295680,179,tuple(3*d for d in six)),
                 three_layers_36_rows=three_layers())
    result = {name:run_case(*case) for name,case in cases.items()}
    examined = deficient = 0
    small_polys = Counter()
    for mask in range(1,1<<6):
        rows = tuple(d for d in range(1,7) if mask & (1<<(d-1)))
        for H in range(max(rows),3*max(rows)+1):
            for m in range(lcm(*rows)):
                examined += 1
                if len(hits(m,H,rows)) < len(rows):
                    deficient += 1
                    small_polys.update(run_case(m,H,rows,True)["polynomials"])
    # With r=b=1, the nonzero linear polynomial can kill the only occupied slot.
    m,H,c = 4,3,1
    assert hits(m,H,(2,3)) == {2:{2,3}}
    assert value((-5,1),-c) % 6 == 0 and value((-5,1),6-c) == 0
    assert value((0,),-c) == value((0,),6-c) == 0
    assert value((-1,1),c) == 0 and value((-1,1),6-c) % 3 != 0
    assert [threshold(i) for i in (2,3,4)] == [2,4,6]
    print(json.dumps(dict(cases=result,exhaustive=dict(examined=examined,deficient=deficient,
                      polynomials=dict(small_polys)),edge_cases=["zero","r=b","wrong sign"]),
                     indent=2,sort_keys=True))


if __name__ == "__main__":
    main()

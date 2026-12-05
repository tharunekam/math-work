"""Find primitive rational points on the 56 twists from checkpoint 32."""
import argparse
import itertools
import json
from collections import defaultdict
from functools import cache
from math import gcd, isqrt
from pathlib import Path
from sympy import factorint, primerange

HERE = Path(__file__).resolve().parent
SEEDS = HERE.parents[1] / "leaf32" / "results.json"


@cache
def factors(n):
    return {int(p): int(e) for p, e in factorint(n).items()}


def primitive(point):
    x, y, z = point
    g = gcd(gcd(x, y), z)
    x, y, z = x // g, y // g, z // g
    return (max(x, y), min(x, y), z)


def twists():
    paired = defaultdict(set)
    for row in json.loads(SEEDS.read_text())["rank2"]:
        d = int(row["D"])
        scale = 1
        for p, e in factors(abs(d)).items():
            scale *= p ** (e // 3)
        sign = 1 if d > 0 else -1
        e = abs(d) // scale**3
        a, b = map(int, row["center"].split("/"))
        x, y, z = map(int, row["Q"])
        pair = [primitive((sign*b, -sign*a, scale)), primitive((sign*x, sign*y, scale*z))]
        assert all(u**3 + v**3 == e * w**3 for u,v,w in pair)
        paired[e].add(tuple(sorted(pair)))
    return paired


def positive_divisors_bounded(powers, limit):
    divs = [1]
    for p, exp in powers.items():
        enlarged = list(divs)
        for v in divs:
            for _ in range(exp):
                v *= p
                if v > limit:
                    break
                enlarged.append(v)
        divs = enlarged
    return divs


def icbrt(n):
    k = 1 << ((n.bit_length() + 2) // 3)
    while True:
        step = (2*k + n//(k*k))//3
        if step >= k:
            return k
        k = step


def enumerate_points(e, limit):
    fe = factors(e)
    found = set()
    for z in range(1, limit + 1):
        n = e * z**3
        f = fe.copy()
        for p, exp in factors(z).items():
            f[p] = f.get(p, 0) + 3*exp
        for s in positive_divisors_bounded(f, icbrt(4*n)):
            w, r = divmod(4*(n//s) - s*s, 3)
            if r or w < 0:
                continue
            t = isqrt(w)
            if t*t != w or (s+t)%2:
                continue
            x, y = (s+t)//2, (s-t)//2
            if gcd(gcd(x,y),z) != 1:
                continue
            assert x**3 + y**3 == n
            found.add((x,y,z))
    return found


def add(p, a, b):
    if a is None or b is None:
        return b if a is None else a
    x,y = a
    u,v = b
    if x == u and (y+v)%p == 0:
        return None
    slope = (3*x*x*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    xx = (slope*slope-x-u)%p
    return xx, (slope*(x-xx)-y)%p


def reductions(e, prime_bound):
    tables = []
    for p0 in primerange(5,prime_bound+1):
        p = int(p0)
        if e % p == 0:
            continue
        c = -432*e**2 % p
        squares = defaultdict(list)
        for y in range(p):
            squares[y*y % p].append(y)
        doubles = {None}
        for x in range(p):
            for y in squares[(x**3 + c)%p]:
                doubles.add(add(p,(x,y),(x,y)))
        tables.append((p,c,doubles))
    return tables


def cert(e, pts, tables):
    witnesses = [None]*7
    for p,c,doubles in tables:
        images = []
        for x,y,z in pts:
            denom = (x+y)%p
            if denom == 0:
                images.append(None)
            else:
                inv = pow(denom,-1,p)
                image = (12*e*z*inv%p, 36*e*(x-y)*inv%p)
                assert (image[1]**2 - image[0]**3-c)%p == 0
                images.append(image)
        for mask in range(1,8):
            if witnesses[mask-1] is not None:
                continue
            image = None
            for i, v in enumerate(images):
                if mask & (1 << i):
                    image = add(p,image,v)
            if image not in doubles:
                witnesses[mask-1] = p
        if all(witnesses):
            return witnesses
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("limit",type=int)
    parser.add_argument("--primes",type=int,default=211)
    args = parser.parse_args()
    rows = []
    for e, pairs in sorted(twists().items()):
        assert icbrt(432*e**2)**3 != 432*e**2
        pts = sorted(enumerate_points(e,args.limit))
        originals = set(itertools.chain.from_iterable(pairs))
        fresh = [r for r in pts if r not in originals]
        witness = None
        if fresh:
            tables = reductions(e,args.primes)
            for (p,q), r in itertools.product(sorted(pairs),fresh):
                primes = cert(e, (p,q,r),tables)
                if primes:
                    witness = {"basis":[p,q,r],"primes_by_nonempty_bitmask":primes}
                    break
        rows.append({"twist": e,"original_pairs":len(pairs),"points":pts,"rank_three":witness})
    print(json.dumps({"denominator_at_most":args.limit,"primes_at_most":args.primes,"twists":rows},indent=2))


if __name__ == "__main__":
    main()

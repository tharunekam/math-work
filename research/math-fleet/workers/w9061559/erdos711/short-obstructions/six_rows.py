"""Enumerate all six-row Hall obstructions in windows of at least 2*n integer slots."""
from itertools import combinations
from math import gcd, lcm
from dataclasses import dataclass

@dataclass(frozen=True)
class Obstruction:
    width: int
    offset: int
    divisors: tuple[int, ...]
    slots: tuple[int, ...]
    normalized_points: tuple[int, ...]


def evaluate(a: int, b: int, c: int, e: int) -> Obstruction | None:
    points = (0, a, b, c, e)
    right = (b, c, e)
    differences = tuple(y-x for x in (0, a) for y in right)
    if len(set(differences)) != 6:
        return None
    modulus_zero = lcm(*right)
    modulus_a = lcm(*(y-a for y in right))
    common = gcd(modulus_zero, modulus_a)
    if a % common:
        return None
    # t = 0 and a are required hits, for their corresponding rows.
    rows = [(y-x, x) for x in (0, a) for y in right]
    before = -e
    after = 2*e
    for d, x in rows:
        first = x % d
        if any(t not in points for t in range(first, e+1, d)):
            return None
        before = max(before, first-d)
        after = min(after, first+((e-first)//d+1)*d)
    # Underlying integer at normalized coordinate zero is a multiple of the first
    # modulus and is -a modulo the second modulus, by the Chinese remainder theorem.
    period = lcm(modulus_zero, modulus_a)
    residue = (-a//common * pow(modulus_zero//common, -1, modulus_a//common)) % (modulus_a//common)
    offset = (residue * modulus_zero + before) % period
    width = after-before-1
    slots = tuple(t-before for t in points)
    divisors = tuple(sorted(differences))
    observed = tuple(t for t in range(1,width+1) if any((offset+t)%d == 0 for d in divisors))
    assert observed == slots
    return Obstruction(width, offset, divisors, slots, points)


def census(nmax: int):
    best = None
    for n in range(4,nmax+1):
        for a,b,c in combinations(range(1,n),3):
            hit = evaluate(a,b,c,n)
            if hit and (best is None or hit.width > best.width or (hit.width == best.width and hit.offset < best.offset)):
                best = hit
        if best and best.width >= 2*n:
            print(n,best,flush=True)

if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser();parser.add_argument('nmax',type=int);census(parser.parse_args().nmax)

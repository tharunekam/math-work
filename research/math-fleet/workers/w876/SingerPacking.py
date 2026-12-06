"""Replay or generate a finite Sidon packing in affine Singer difference sets.

Run without arguments for the independent integer-coordinate check. All commands
use only Python's standard library. The finite search does not estimate density.
"""

import argparse
from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt
from random import Random


# The kth row lies in [4^k, 3*4^k/2), starting at k=2.
WITNESS = (
    (16, 20, 22),
    (64, 65, 78, 88, 93),
    (256, 264, 276, 303, 310),
    (1024, 1049, 1060, 1079, 1196, 1218, 1253, 1322, 1353, 1385),
    (4096, 4113, 4203, 4378, 4538, 4613, 4954, 4970, 5088, 5203, 5291,
     5603, 5644, 5662, 5821, 5977),
    (16384, 16536, 16574, 16876, 17363, 17587, 17959, 18146, 18778, 19208,
     19346, 19839, 20456, 20569, 21036, 21152, 21692, 21918, 22847, 23268,
     23488, 23830, 24015, 24320, 24385),
)

# Prime, cyclic multiplier and cut used to produce each archived block.
AFFINE_IMAGES = ((2, 1, 1), (5, 1, 0), (7, 10, 10), (19, 338, 302),
                 (43, 1592, 85), (89, 7720, 1147))


def differences(points):
    return {b - a for a, b in combinations(points, 2)}


def verify(blocks):
    """Direct verification of coordinates, independent of the graph search."""
    points = []
    for k, block in enumerate(blocks, 2):
        scale = 4**k
        assert list(block) == sorted(set(block)) and len(block) > 0
        assert scale <= block[0] and block[-1] < 3 * scale // 2
        points.extend(block)
    pairs = list(combinations_with_replacement(points, 2))
    assert len(set(a + b for a, b in pairs)) == len(pairs)
    assert len(differences(points)) == len(points) * (len(points) - 1) // 2
    print(f'{len(points)} points, {len(pairs)} distinct unordered pair sums, '
          f'maximum {max(points)}, block sizes {[len(b) for b in blocks]}')


def singer(prime):
    """A projective orbit in F_(q^3), with the points of one line retained."""
    q = prime
    v = q*q + q + 1
    for a in range(1, q):
        for b in range(q):
            for c in range(q):
                # A cubic over a field is irreducible exactly when it has no root.
                if any((r**3 - c*r*r - b*r - a) % q == 0 for r in range(q)):
                    continue
                x, y, z = 1, 0, 0
                line = []
                for e in range(v):
                    if z == 0:
                        line.append(e)
                    # Multiply x+yT+zT² by T modulo T³-cT²-bT-a.
                    x, y, z = a*z % q, (x + b*z) % q, (y + c*z) % q
                    if y == z == 0:
                        break
                if e + 1 == v:
                    assert len(line) == q + 1
                    assert {(j-i) % v for i in line for j in line if i != j} == set(range(1, v))
                    return line, v
    raise ValueError(f'No projective cycle of length {v} found')


def independent(points, forbidden):
    """Maximum clique of the compatibility graph, with a greedy coloring bound."""
    n = len(points)
    all_vertices = (1 << n) - 1
    adjacent = [all_vertices ^ (1 << i) for i in range(n)]
    for i, j in combinations(range(n), 2):
        if points[j] - points[i] in forbidden:
            adjacent[i] &= ~(1 << j)
            adjacent[j] &= ~(1 << i)
    best = 0

    def search(candidates, chosen):
        nonlocal best
        size = chosen.bit_count()
        if size + candidates.bit_count() <= best.bit_count():
            return
        order, bounds = [], []
        uncolored, color = candidates, 0
        while uncolored:
            color += 1
            available = uncolored
            while available:
                bit = available & -available
                vertex = bit.bit_length() - 1
                order.append(vertex)
                bounds.append(color)
                uncolored ^= bit
                available &= ~(bit | adjacent[vertex])
        for vertex, bound in zip(reversed(order), reversed(bounds)):
            if size + bound <= best.bit_count():
                return
            bit = 1 << vertex
            common = candidates & adjacent[vertex]
            if common:
                search(common, chosen | bit)
            elif size + 1 > best.bit_count():
                best = chosen | bit
            candidates &= ~bit

    search(all_vertices, 0)
    return [x for i, x in enumerate(points) if best & (1 << i)]


def affine_points(base, v, u, cut):
    return sorted((u*x - cut) % v for x in base)


def verify_images():
    """Rebuild the six pools and independently optimize the archived orientations."""
    old = []
    for k, (block, (q, u, cut)) in enumerate(zip(WITNESS, AFFINE_IMAGES), 2):
        base, v = singer(q)
        pool = affine_points(base, v, u, cut)
        assert gcd(u, v) == 1
        assert {x-4**k for x in block} <= set(pool)
        assert len(independent(pool, differences(old))) == len(block)
        old.extend(block)
    print('All six archived blocks are maximum in their individual affine images.')


def generate():
    """Regenerate the archived witness by a deterministic search over affine images."""
    rng = Random(119102)
    blocks, old = [], []
    for k in range(2, 8):
        width = 4**k // 2
        q = max(p for p in range(2, isqrt(width)+1)
                if p*p+p+1 <= width and all(p % d for d in range(2, isqrt(p)+1)))
        base, v = singer(q)
        units = [u for u in range(1, v) if gcd(u, v) == 1]
        if len(units) > 42:
            units = [1] + rng.sample(units[1:], 15 if k < 7 else 2)
        best, score = [], (-1, -1)
        forbidden = differences(old)
        for u in units:
            cuts = [u*x % v for x in base]
            if k == 7:
                cuts = rng.sample(cuts, 6)
            for cut in cuts:
                block = independent(affine_points(base, v, u, cut), forbidden)
                candidate = (len(block), sum(differences(block)))
                if candidate > score:
                    best, score = block, candidate
        new = [4**k + x for x in best]
        print(f'k={k}, q={q}, block={new}', flush=True)
        blocks.append(new)
        old.extend(new)
    verify(blocks)
    assert tuple(map(tuple, blocks)) == WITNESS


def check_small_obstructions():
    stride_cases = deletion_cases = 0
    for v in range(3, 15):
        for mask in range(1 << v):
            coords = [a for a in range(v) if mask & (1 << a)]
            ordinary = differences(coords)
            cyclic = ordinary | {v - d for d in ordinary}
            for r in range(1, isqrt(v)+1):
                D = r * (r+1)
                if D < v:
                    need = set(range(r, D+1, r))
                    if need <= cyclic:
                        stride_cases += 1
                        assert ordinary & need
            for c in range(3):
                D = c*c + 3*c + 2
                if D >= v or not all(d in cyclic for d in range(1, D+1)):
                    continue
                for removed in combinations(coords, c):
                    remaining = mask
                    for a in removed:
                        remaining ^= 1 << a
                    deletion_cases += 1
                    assert any(remaining & (remaining >> d) for d in range(1, D+1))
    print(f'{stride_cases} qualifying stride cases and {deletion_cases} '
          'qualifying erasure cases passed for 3 ≤ v ≤ 14.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--images', action='store_true', help='verify archived cyclic origins and optimal sizes')
    parser.add_argument('--generate', action='store_true', help='run the deterministic finite search')
    parser.add_argument('--exhaustive', action='store_true', help='check all small-modulus obstruction cases')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run Python without -O so validation assertions are active.')
    verify(WITNESS)
    if args.images:
        verify_images()
    if args.generate:
        generate()
    if args.exhaustive:
        check_small_obstructions()

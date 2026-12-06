"""Check the finite alignment and occupancy calculations in AlignedRulers.md."""
from itertools import combinations
from SingerPacking import singer


def unsigned_residue(a, b, modulus):
    return min((a - b) % modulus, (b - a) % modulus)


def check_outliers(q):
    points, v = singer(q)
    ruler = set(points)
    for mask in range(1 << v):
        old = {i for i in range(v) if mask & (1 << i)}
        sizes = [sum((a - t) % v in ruler for a in old) for t in range(v)]
        m, n = max(sizes), len(old)
        budget = sum(max(0, size-1) for size in sizes)
        assert sum(size*(size-1) for size in sizes) == n*(n-1)
        if n >= 2:
            h = n-m
            assert n*(n-1) <= m*budget
            assert (m-1) + m*h <= budget <= (m-1) + m*h + h*(h-1)//2
            assert h*n*(n-1) <= budget**2
        forbidden = {unsigned_residue(a, b, v) for a, b in combinations(old, 2)}
        aligned = sorted(old & ruler)
        g, h = len(aligned), len(old) - len(aligned)
        # Leave at most one shared label. Each remaining conflict uses an outlier.
        keep = ruler.difference(aligned[1:])
        edges = [(a, b) for a, b in combinations(sorted(keep), 2)
                 if unsigned_residue(a, b, v) in forbidden]
        assert len(edges) <= h*g + h*(h-1)//2
        keep.difference_update(a for a, _ in edges)
        assert all(unsigned_residue(a, b, v) not in forbidden for a, b in combinations(keep, 2))
        assert len(ruler - keep) <= max(0, g-1) + h*g + h*(h-1)//2
    return 1 << v


def multiplier_intersections(q, exponents):
    """Maximum common labels after translation of a signed unit multiple."""
    from math import gcd
    points, v = singer(q)
    answer = []
    for u in exponents:
        if gcd(u, v) != 1:
            continue
        maxima = []
        for sign in (1, -1):
            counts = [0] * v
            for a in points:
                for b in points:
                    counts[(sign*u*a-b) % v] += 1
            maxima.append(max(counts))
        if 2 <= u < q:
            assert maxima[0] <= u and maxima[1] <= 2*u
        if u == q:
            assert maxima[0] == len(points)
        answer.append((u, *maxima))
    return answer


def check_windows(q):
    points, v = singer(q)
    k, ruler = len(points), set(points)
    assert v == k*k - k + 1
    prefix = [0]
    for i in range(2*v):
        prefix.append(prefix[-1] + int(i % v in ruler))
    good = set(range(v))
    qualified = []
    for j in range(v.bit_length()):
        length = 1 << j
        if 2*length > v:
            break
        # X(t) counts (R+t) in [length,2*length). All arithmetic is integral.
        starts = [(length-t) % v for t in range(v)]
        counts = [prefix[a+length] - prefix[a] for a in starts]
        assert sum(counts) == k*length
        assert sum((v*x-k*length)**2 for x in counts) == v*(k-1)*length*(v-length)
        if k*length >= 16*v:
            qualified.append(length)
            good.intersection_update(t for t, x in enumerate(counts) if 2*v*x >= k*length)
    assert 2*len(good) >= v
    return v, qualified, len(good)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run Python without -O so validation assertions are active.')
    cases = sum(check_outliers(q) for q in (2, 3))
    assert cases == 8320
    print(f'{cases} outlier configurations verified')
    for q in (89, 127):
        print(f'q={q}, modulus, qualified lengths, good shifts: {check_windows(q)}')
    print('q=127; (u, positive maximum, negative maximum):',
          multiplier_intersections(127, (2, 3, 4, 5, 7, 127)))

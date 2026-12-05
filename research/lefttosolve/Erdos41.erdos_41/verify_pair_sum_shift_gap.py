"""Exact checks of the four-term multiplicity gap and its fixed-lag extremizers."""

from collections import Counter
from itertools import combinations, combinations_with_replacement


def b3(a):
    seen = set()
    for x, y, z in combinations_with_replacement(a, 3):
        value = x+y+z
        if value in seen:
            return False
        seen.add(value)
    return True


def data(a):
    sums = {x+y for x, y in combinations_with_replacement(a, 2)}
    differences = {x-y for x in a for y in a}
    return sums, differences


def construction(m):
    assert m >= 3 and m % 2 == 1
    base = 24*m+25
    centers = [base**(i+2) for i in range(m)]
    path = [base]
    for j in range(2*m):
        path.append(2*centers[j % m]-path[-1]+(1 if j % 2 else -1))
    offset = 1-min(path+centers)
    return sorted(x+offset for x in path+centers)


def cut(m, mask):
    n = 2*m
    part = [(mask >> i) & 1 for i in range(n)]
    cycle = sum(part[i] != part[(i+1) % n] for i in range(n))
    chord = sum(2*(part[i] != part[i+m]) for i in range(m))
    return cycle + chord


def main():
    checked = 0
    sets = 0
    for n in range(2, 7):
        for a in combinations(range(19), n):
            if a[0] != 0 or not b3(a):
                continue
            sets += 1
            sums, ds = data(a)
            counts = Counter(x-y for x in sums for y in sums if x > y)
            for t, r in counts.items():
                if t in ds:
                    assert r == n
                else:
                    assert 3*r <= 2*n + int(t % 2 == 0 and t//2 in ds)
                checked += 1
    cut_checks = 0
    for m in (3, 5, 7):
        for mask in range(1, (1 << (2*m))-1):
            assert cut(m, mask) >= 4
            cut_checks += 1
    results = []
    for m in range(3, 24, 2):
        a = construction(m)
        assert len(a) == 3*m+1 and len(set(a)) == len(a)
        assert b3(a)
        sums, ds = data(a)
        r = sum(x-1 in sums for x in sums)
        assert 1 not in ds and r == 2*m == (2*len(a))//3
        results.append((m, len(a), r))
    print(f'{sets} finite B3 sets, {checked} exact nonzero shift counts, '
          f'{cut_checks} antipodal cut checks')
    print('odd m, number of elements, r(1):', results)


if __name__ == '__main__':
    main()

"""Exact site compression preserving every assignment of the remaining rows."""
from functools import reduce
from itertools import combinations, product
from math import gcd, prod
from random import Random


def coefficients(site, moduli):
    row = [1]
    for p in moduli:
        residue = site % p
        row = [-residue * x for x in row] + row
    return row


def primitive(row):
    divisor = reduce(gcd, row, 0)
    return [x // divisor for x in row] if divisor else row


def spanning_sites(sites, moduli):
    pivots = {}
    selected = []
    for site in sites:
        row = coefficients(site, moduli)
        for col, basis in sorted(pivots.items()):
            if row[col]:
                scale, coeff = basis[col], row[col]
                row = primitive([scale * a - coeff * b for a, b in zip(row, basis)])
        pivot = next((i for i, value in enumerate(row) if value), None)
        if pivot is not None:
            pivots[pivot] = row
            selected.append(site)
        if len(selected) == 1 << len(moduli):
            break
    return selected


def covered(site, moduli, assignment):
    return any(site % p == r for p, r in zip(moduli, assignment))


def same_assignments(sites, selected, moduli):
    assert set(selected) <= set(sites)
    assert len(selected) <= 1 << len(moduli)
    for r in product(*(range(p) for p in moduli)):
        assert all(covered(b, moduli, r) for b in sites) == all(covered(b, moduli, r) for b in selected)


def crt_site(word, primes):
    period = prod(primes)
    x = sum(a * (period // p) * pow(period // p, -1, p) for a, p in zip(word, primes))
    return 1 + (x - 1) % period


def replay():
    moduli = (2, 3, 5)
    cases = 0
    for k in range(4):
        ps = moduli[:k]
        for size in range(9):
            for group in combinations(range(8), size):
                same_assignments(group, spanning_sites(group, ps), ps)
                cases += 1
    print(f"{cases} exhaustive site-set and modulus-prefix controls (all legal assignments per case).")

    prng = Random(687)
    cases = 0
    for ps in ((2, 3, 5, 7), (4, 6, 8), (2, 2, 3), (1, 3, 7), (7, 11)):
        for _ in range(16):
            sites = prng.sample(range(1, 91), prng.randrange(1, 50))
            same_assignments(sites, spanning_sites(sites, ps), ps)
            cases += 1
    print(f"{cases} seeded controls, including repeated and noncoprime moduli.")

    for k in range(7):
        ps = (2, 3, 5, 7, 11, 13)[:k]
        words = list(product((0, 1), repeat=k))
        sites = [crt_site(w, ps) for w in words]
        selected = spanning_sites(sites, ps)
        assert len(selected) == len(sites) == 1 << k
        for site, w in zip(sites, words):
            opposite = tuple(1 - b for b in w)
            assert [s for s in sites if not covered(s, ps, opposite)] == [site]
        print(f"k={k}, sites={len(sites)}, exact rank={len(selected)}, every site witnessed indispensable.")


if __name__ == '__main__':
    replay()

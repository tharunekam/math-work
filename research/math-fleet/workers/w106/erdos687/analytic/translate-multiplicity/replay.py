"""Independent controls for the conditional multiplicity formulas."""
from itertools import combinations, product
from math import comb, factorial, gcd, prod


def histogram_count(sites, primes):
    count = 0
    for residues in product(*(range(p) for p in primes)):
        if all(any(a % p == r for p, r in zip(primes, residues)) for a in sites):
            count += 1
    return count


def inclusion_count(m, primes):
    return sum((-1)**j * comb(m, j) * prod(p-j for p in primes)
               for j in range(m+1))


def recurrence(m, primes):
    counts = [1] + [0]*m
    for p in primes:
        counts = [(p-m+j)*n + ((m-j+1)*counts[j-1] if j else 0)
                  for j, n in enumerate(counts)]
    return counts[m]


def cases():
    checked = exact = inequalities = 0
    prime_list = (2, 3, 5, 7)
    for k in range(1, 5):
        for tail in combinations(prime_list, k):
            for m in range(0, min(k+2, 7)+1):
                for sites in combinations(range(7), m):
                    found = histogram_count(sites, tail)
                    capacities = {p:max((sum(a % p == r for a in sites) for r in range(p)), default=0)
                                  for p in tail}
                    checked += 1
                    if all(capacities[p] <= 1 for p in tail):
                        assert found == inclusion_count(m, tail) == recurrence(m, tail)
                        exact += 1
                    if m <= k:
                        for chosen in combinations(tail, m):
                            left = found * prod(capacities[p] for p in chosen)
                            right = factorial(m)*prod(p for p in tail if p not in chosen)
                            assert left >= right, (sites, tail, chosen)
                            inequalities += 1
    print(f'Exhaustive fractional-capacity checks: {checked} site/modulus sets, {inequalities} eligible subsets.')
    print(f'Exact agreement of direct enumeration, inclusion-exclusion, and the occupancy recurrence: {exact} cases.')


def period():
    primes = (2,3,5,7)
    tail = (5,7)
    frozen = (2,3)
    P = prod(primes)
    checks = 0
    for h in range(1,12):
        for fixed in product(*(range(p) for p in frozen)):
            sites = [a for a in range(1,h+1) if all(a % p != r for p,r in zip(frozen,fixed))]
            actual = sum(all(gcd(b+a,P) > 1 for a in range(1,h+1)) for b in range(P)
                         if all((-b)%p == r for p,r in zip(frozen,fixed)))
            assert actual == histogram_count(sites,tail)
            checks += 1
    print(f'Direct integer-start CRT checks on P=210: {checks} frozen-profile/window pairs.')


if __name__ == '__main__':
    cases()
    period()

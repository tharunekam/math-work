"""Exhaust the prime matching period and every residue set in small fields."""
from itertools import count
from math import prod

PRIMES = (2, 3, 5, 7, 11, 13, 17)


def all_offsets_match(primes, width):
    for offset in range(prod(primes)):
        occupants = {}
        def augment(index, visited):
            d = primes[index]
            for pos in range(d - offset % d, width + 1, d):
                if pos in visited:
                    continue
                visited.add(pos)
                if pos not in occupants or augment(occupants[pos], visited):
                    occupants[pos] = index
                    return True
            return False
        if any(not augment(i, set()) for i in range(len(primes))):
            return False
    return True


for n in (2, 3, 5, 7, 11, 13):
    primes = [p for p in PRIMES if p <= n]
    h = next(width for width in count(max(primes)) if all_offsets_match(primes, width))
    q = next(p for p in PRIMES if p > n)
    k = (2*h+n-1)//n
    weight = sum(p for p in primes if 2*p > n)
    scalar = q*(q-1)*((h+q-1)//q)
    patterns = [[sum(1 << ((a+j*d) % q) for j in range(k)) for a in range(q)]
                for d in range(1, n+1)]
    assert k <= q
    for mask in range(1 << q):
        directions = sum(any(mask & ap == ap for ap in starts) for starts in patterns)
        assert directions*weight <= scalar*mask.bit_count()
    print(f'n={n}, h={h}, q={q}, k={k}, weight={weight}, residue sets={1<<q}', flush=True)

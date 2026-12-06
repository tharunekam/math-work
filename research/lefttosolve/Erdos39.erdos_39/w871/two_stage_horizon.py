"""Verify the short cyclic blocks and the common prime ruler through scale 120."""
from math import comb
from cyclic_horizon import ceil_div
from review_bands import certificate, required_count

SHORT_PRIME = 34_153_843
WIDTH = 368_781_712_411_557
PRIME = 371_000_000_000_057
ORDER = (71,70,69,68,67,66,65,64,63,62,61,60,59,58,42,57,56,43,55,44,54,45,53,52,46,51,47,50,49,48)


def verify():
    sizes = [required_count(j) for j in range(121)]
    primes = {}
    for p in (SHORT_PRIME, PRIME):
        certificate(p, primes)

    # The standard certified family through 41 is reused. Its largest span is 4,918,589.
    assert WIDTH >= 4_918_589
    D = sum(comb(k, 2) for k in sizes[:42])
    modulus = SHORT_PRIME * (SHORT_PRIME - 1)
    free = SHORT_PRIME - 1
    assert sorted(ORDER) == list(range(42, 72))
    slacks = []
    for j in ORDER:
        window = min(WIDTH + 1, 1 << j, modulus)
        independent = max(free - D, ceil_div(free**2, free + 2 * D))
        supply = ceil_div(window * independent, modulus)
        assert supply >= sizes[j]
        slacks.append(supply - sizes[j])
        free -= sizes[j]

    p = PRIME
    half = (p - 1) // 2
    assert p % 4 == 1
    k = sizes[72]
    assert (k - 1)**2 <= half and p > WIDTH
    assert p * (k - 1) + (k - 1)**2 < 1 << 72

    k = sizes[73]
    center = (p - 1) // 2
    lo = -(k // 2)
    hi = lo + k - 1
    base = (3 * p + 1) // 4
    peak = max(lo * (lo - 1), hi * (hi - 1))
    assert half < base and base + peak < p
    assert p + 2 * lo > WIDTH
    assert 0 <= p * (k - 1) + hi * (hi - 1) - lo * (lo - 1) < 1 << 73

    broad = (p * (p - 1) + half).bit_length()
    pos = sizes[72]
    for j in range(74, broad):
        length = 2 * sizes[j] - 1
        end = pos + length - 1
        assert 2 * end + 1 <= half and end < center + lo
        assert p * (length - 1) + half < 1 << j
        pos = end + 1
    assert 2 * p - half > WIDTH
    capacity = (p - 1) // 4 - pos - sizes[73]
    loads = [0] * 4
    groups = [[] for _ in loads]
    for j in range(120, broad - 1, -1):
        index = min(range(4), key=loads.__getitem__)
        loads[index] += sizes[j]
        groups[index].append(j)
    assert max(loads) <= capacity
    assert sum(loads) == sum(sizes[broad:])
    print('Short cyclic ruler:', SHORT_PRIME, 'old differences:', D,
          'max span:', WIDTH, 'minimum spare marks:', min(slacks))
    print('Long ruler:', p, 'full-length bins from:', broad, 'capacity each:', capacity)
    for group, load in zip(groups, loads):
        print('scales', group, 'load', load, 'slack', capacity - load)
    print('Total marks:', sum(sizes), 'last block:', sizes[-1],
          'Lucas certificate nodes:', len(primes))


if __name__ == '__main__':
    verify()

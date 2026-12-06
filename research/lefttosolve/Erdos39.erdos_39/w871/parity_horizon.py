"""Exact arithmetic certificate for dyadic Sidon blocks on scales 0 through 118."""

from band_rulers import ruler
from review_bands import certificate, required_count, seed


def check():
    upper = 118
    sizes = [required_count(j) for j in range(upper + 1)]
    small = seed()
    assert len(small) == 23
    width = max(row[-1] - row[0] for row in small)
    assert width == 29
    primes = {}
    for first, last, q in [(23, 28, 67), (29, 41, 3067), (42, 69, 17_737_747)]:
        certificate(q, primes)
        assert q > width
        start = 0
        for j in range(first, last + 1):
            end = start + sizes[j] - 1
            assert end < q
            span = ruler(q, end) - ruler(q, start)
            assert 0 <= span < 2**j
            width = max(width, span)
            start = end + 1
        print(f"{first}..{last}: prime={q}, ranks={start}, maximum span={width}")
    assert width == 170_980_483_058_100

    p = 170_980_501_294_949
    certificate(p, primes)
    half = (p - 1) // 2
    assert p % 4 == 1 and p - 2 * sizes[71] > width
    assert (sizes[70] - 1)**2 <= half and sizes[71]**2 <= half
    first_span = p * (sizes[70] - 1) + (sizes[70] - 1)**2
    last_span = p * (sizes[71] - 1) + 1 - sizes[71]**2
    assert 0 <= first_span < 2**70 and 0 <= last_span < 2**71
    assert 2*p - half > width
    assert sizes[70] <= p - sizes[71]

    # The largest possible span inside a single half is p*(p-1)+half.
    worst_span = p * (p - 1) + half
    broad_from = worst_span.bit_length()
    assert broad_from == 95 and worst_span < 2**broad_from
    next_index = sizes[70]
    for j in range(72, broad_from):
        length = 2 * sizes[j] - 1
        end = next_index + length - 1
        assert end < p // 4 and end < p - sizes[71]
        assert 2 * end + 1 <= half
        assert p * (length - 1) + half < 2**j
        next_index = end + 1

    # Throw away whole early windows, including every unchosen rank.
    reserved = next_index + sizes[71]
    capacity = (p - 1) // 4 - reserved
    loads = [0] * 4
    groups = [[] for _ in loads]
    for j in range(upper, broad_from - 1, -1):
        bucket = min(range(4), key=loads.__getitem__)
        loads[bucket] += sizes[j]
        groups[bucket].append(j)
    assert max(loads) <= capacity
    assert sum(loads) == sum(sizes[broad_from:])
    assert sizes[118] == 40_031_996_687_738
    print(f"70..118: prime={p}, reserved={reserved}, capacity per bin={capacity}")
    for group, load in zip(groups, loads):
        print(f"scales={group}, load={load}, slack={capacity-load}")
    print(f"119 scales; final block={sizes[-1]}; primes certified={len(primes)}")


if __name__ == "__main__":
    check()

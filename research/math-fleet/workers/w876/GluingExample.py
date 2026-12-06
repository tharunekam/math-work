"""Replay one integer gluing step using the cyclic Singer generator in SingerPacking.py."""

from itertools import combinations, combinations_with_replacement

from SingerPacking import singer


def main():
    old = (1, 2, 4)
    q = 419
    assert 100 * max(old) < q
    ruler, v = singer(q)
    assert v == q * q + q + 1 and v % q == 1
    ruler = set(ruler)
    old_differences = {b - a for a, b in combinations(old, 2)}
    removed = set()
    for difference in old_differences:
        endpoints = [b for b in ruler if (b - difference) % v in ruler]
        assert len(endpoints) == 1
        removed.add(endpoints[0])

    survivors = ruler - removed
    width = q // 4
    def in_arc(x, start):
        return (x - start) % q < width
    first_residue = max(range(q), key=lambda start: sum(in_arc(x, start) for x in survivors))
    chosen = {x for x in survivors if in_arc(x, first_residue)}
    assert q * len(chosen) >= width * len(survivors)

    balance = lowest = cut = 0
    for site in range(v):
        balance += (v if site in chosen else 0) - len(chosen)
        if balance < lowest:
            lowest, cut = balance, site + 1
    assert balance == 0
    rotated = {(x - cut) % v for x in chosen}
    assert {x < cut for x in chosen} == {False, True}
    for x in chosen:
        assert ((x - cut) % v) % q == (x % q - cut + int(x < cut)) % q
    count = 0
    for length in range(1, v + 1):
        count += int(length - 1 in rotated)
        assert count * v >= length * len(chosen)

    band_start = (q - width) // 2
    lower = 3 * max(old) + 1
    shift = lower + (band_start - first_residue + cut - lower) % q
    new = sorted(shift + x for x in rotated)
    assert 3 * max(old) < shift <= 3 * max(old) + q
    assert all(band_start <= x % q <= band_start + width for x in new)
    assert all((x + y - z) % q > max(old) for x, y in
               combinations_with_replacement(new, 2) for z in new)
    assert old_differences.isdisjoint(y - x for x, y in combinations(new, 2))
    points = sorted((*old, *new))
    sums = [a + b for a, b in combinations_with_replacement(points, 2)]
    assert len(set(sums)) == len(sums)
    print(f"q={q}, v={v}, removed={sorted(removed)}, arc_start={first_residue}, cut={cut}, "
          f"shift={shift}, retained={len(new)}, total={len(points)}, "
          f"wrapped={sum(x < cut for x in chosen)}, distinct sums={len(sums)}, "
          f"maximum={points[-1]}")


if __name__ == "__main__":
    main()

"""Prove the minimum number of old membership changes through the next seam row."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path

from fixed_4096_barrier import check, interval
from packed_check import verify


def row(support, n):
    return sum(n - x in support for x in support)


def prove(original, barrier, repaired):
    check(original, barrier)
    verify(repaired)
    earlier = json.loads(original.read_text())
    later = json.loads(repaired.read_text())
    h = earlier['horizon']
    n = json.loads(barrier.read_text())['obstruction_row']
    a = set(earlier['elements'])
    b = set(later['elements'])
    assert hashlib.sha256(repaired.read_bytes()).hexdigest() == (
        '6c29a247aecbdb1e32f707393026c90dde023bc7ecf68f496aca579bd4d17857')
    assert h == 4096 and n == 4098 and later['horizon'] == n + 2
    assert a - b == {3969} and (b - a) & set(range(h)) == {3970, 4095}
    assert {x for x in b if x >= h} == {4096, 4097, 4098}
    assert [row(b, m) for m in range(h, n + 2)] == [30, 26, 16, 32]

    # Attaining the previous lower bound of two earlier edits requires attaining
    # every available new/old pair and the full increase of two on each edit.
    # Thus both edits are additions to old reflection partners, and every tail
    # entry through n is forced. An inserted diagonal gives only one and a pair
    # between the two inserted entries gives only two contributions in total.
    tail = set(range(h, n + 1))
    assert all(n - x in a for x in tail)
    base = a | tail
    assert interval(n)[0] - row(base, n) == 4
    candidates = sorted(n - x for x in a if 0 <= n - x < h and n - x not in a)
    base_counts = [row(base, m) for m in range(n + 1)]
    bounds = [interval(m) if m >= 64 else (0, 2 * h) for m in range(n + 1)]
    safe = []
    for j in candidates:
        increments = {j + x: 2 for x in base if 64 <= j + x <= n}
        if 64 <= 2 * j <= n:
            increments[2 * j] = 1
        if all(base_counts[m] + change <= bounds[m][1] for m, change in increments.items()):
            safe.append(j)
    remaining = 0
    for x, y in itertools.combinations(safe, 2):
        trial = base | {x, y}
        counts = base_counts.copy()
        for j in (x, y):
            for z in base:
                if j + z <= n:
                    counts[j + z] += 2
            if 2 * j <= n:
                counts[2 * j] += 1
        if x + y <= n:
            counts[x + y] += 2
        if any(not lo <= count <= hi for count, (lo, hi) in zip(counts[64:], bounds[64:])):
            continue
        remaining += 1
        # The optional entry n+1 can only increase this already excessive count.
        assert row(trial, n + 1) == 34 > interval(n + 1)[1]
    assert (len(candidates), len(safe), remaining) == (318, 14, 36)
    print('All 36 viable two-edit repairs have 34 representations of 4099, '
          'above its upper bound of 32. The three-edit witness reaches horizon 4100.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('original', type=Path)
    parser.add_argument('barrier', type=Path)
    parser.add_argument('repaired', type=Path)
    args = parser.parse_args()
    prove(args.original, args.barrier, args.repaired)

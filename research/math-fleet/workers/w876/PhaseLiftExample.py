"""Exact cyclic three-lift stage and every rotation-prefix inequality."""

from itertools import combinations, combinations_with_replacement


def crt_ruler(q):
    for g in range(2, q):
        powers = [pow(g, i, q) for i in range(q - 1)]
        if len(set(powers)) == q - 1:
            break
    else:
        raise ValueError("no primitive root")
    return {i + (q - 1) * ((i - y) % q) for i, y in enumerate(powers)}


def main():
    old = (1, 2, 4)
    q = 251
    v = q * (q - 1)
    period, slope = 3*v, 3*q-2
    ruler = crt_ruler(q)
    assert len({(a-b) % v for a in ruler for b in ruler if a != b}) == (q-1)*(q-2)
    removed = set()
    for a, b in combinations(old, 2):
        endpoints = [r for r in ruler if (r-(b-a)) % v in ruler]
        assert len(endpoints) <= 1
        removed.update(endpoints)
    pool = {r+k*v for r in ruler-removed for k in range(3)}

    width = 59_000
    assert width < v
    histogram = [0] * period
    for r in pool:
        histogram[slope*r % period] += 1
    count = best = sum(histogram[:width])
    first = 0
    for start in range(1, period):
        count += histogram[(start+width-1) % period] - histogram[start-1]
        if count > best:
            best, first = count, start
    chosen = {r for r in pool if (slope*r-first) % period < width}
    assert len(chosen) == best and best*period >= width*len(pool)
    assert len({r % v for r in chosen}) == len(chosen)

    balance = smallest = cut = 0
    for r in range(period):
        balance += period*int(r in chosen) - best
        if balance < smallest:
            smallest, cut = balance, r+1
    assert balance == 0
    rotated = {(r-cut) % period for r in chosen}
    count = 0
    for length in range(1,period+1):
        count += int(length-1 in rotated)
        assert count*period >= length*best

    lower = 3*max(old)+1
    center_start = (period-width)//2
    shifted_first = (first-slope*cut) % period
    gap = (center_start-shifted_first-lower*slope) % period
    shift = lower + (gap+slope-1)//slope
    band_start = (shifted_first+shift*slope) % period
    band_end = band_start + width-1
    old_high = max(slope*a % period for a in old)
    assert center_start <= band_start < center_start+slope <= band_end < period
    assert old_high+band_end < min(period, 2*band_start)
    assert 2*band_end < period+band_start
    block = sorted(shift+r for r in rotated)
    assert all(band_start <= slope*r % period <= band_end for r in block)
    labels = {r % v for r in block}
    assert len(labels) == len(block)
    forbidden = {b-a for a,b in combinations(old,2)}
    assert forbidden.isdisjoint((a-b) % v for a in labels for b in labels if a!=b)
    points = [*old,*block]
    pairs = {a+b for a,b in combinations_with_replacement(points,2)}
    assert len(pairs)*2 == len(points)*(len(points)+1)
    landmark = period+shift
    assert len(points)**2*4 > landmark
    print(f"q={q}, v={v}, removed={len(removed)}, start={first}, cut={cut}, "
          f"shift={shift}, retained={best}, points={len(points)}, pairs={len(pairs)}, "
          f"landmark={landmark}")


if __name__ == "__main__":
    main()

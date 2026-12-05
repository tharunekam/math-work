"""Reduce a rainbow-matching instance on short paths to a full partial primorial cover."""
from collections import Counter
import argparse
import json
from math import isqrt
from pathlib import Path


def primes_to(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(len(flags[p*p::p]))
    return [p for p in range(2, bound + 1) if flags[p]]


def choose_colors(candidates, count):
    """Require distinct unordered pair sums, including pairs of equal elements."""
    selected = []
    sums = set()
    for p in candidates:
        new = {p+a for a in selected} | {2*p}
        if new.isdisjoint(sums):
            selected.append(p)
            sums.update(new)
            if len(selected) == count:
                break
    return selected


def place(paths, palette, scale, small):
    selected = set(palette.values())
    geometry = []
    forbidden_positions = set()
    for path in paths:
        partial = [0]
        for i, label in enumerate(path):
            delta = 2 * palette[label]
            partial.append(partial[-1] + (delta if i % 2 == 0 else -delta))
        for a in range((3*scale+99)//100, 4*scale//100 + 1):
            group = [a+c for c in partial]
            if any(t in forbidden_positions or any(t % r == 0 for r in small) for t in group):
                continue
            geometry.append(group)
            for t in group:
                forbidden_positions.add(t)
                for q in selected:
                    forbidden_positions.add(t-2*q)
                    forbidden_positions.add(t+2*q)
            break
        else:
            return None
    return geometry


def construct(paths, threshold):
    paths = [list(row) for row in paths]
    colors = sorted({c for path in paths for c in path})
    assert colors and all(len(p) <= 3 for p in paths)
    assert all(a != b for p in paths for a,b in zip(p,p[1:]))
    assert max(Counter(c for p in paths for c in p).values()) <= 2
    n = sum(len(p)+1 for p in paths)
    assert 0 < threshold <= min(n//2, len(colors))
    isolate_count = max(0, len(colors) + threshold - n)
    dummy_count = max(0, n - len(colors) - threshold)
    paths += [[] for _ in range(isolate_count)]
    n += isolate_count
    small = primes_to(max(3, n))
    scale = max(1000, 10*n)
    while True:
        initial = primes_to(3*scale)
        band = [p for p in initial if scale <= p <= 101*scale//100]
        pool = max(([p for p in band if p%3 == r] for r in (1,2)), key=len)
        special = choose_colors(pool, len(colors))
        if len(special) == len(colors):
            palette = dict(zip(colors,special))
            geometry = place(paths,palette,scale,small)
            dummies = [p for p in initial if 21*scale//10 < p][:dummy_count]
            if geometry is not None and len(dummies) == dummy_count:
                break
        scale *= 2
    points = [t for group in geometry for t in group]
    want = set(points)
    assert len(want) == n
    lo, hi = min(points), max(points)
    assert hi-lo < 4*min(special)
    flags = bytearray([1]) * (hi-lo+1)
    for p in small:
        first = (-lo) % p
        flags[first::p] = bytes(len(flags[first::p]))
    unwanted = [lo+j for j,v in enumerate(flags) if v and lo+j not in want]
    stop = 3*scale
    primes = initial
    fixing = []
    while len(fixing) < len(unwanted):
        stop = min(2*stop, scale*scale)
        primes = primes_to(stop)
        fixing = [p for p in primes if p > 3*scale][:len(unwanted)]
        if stop == scale*scale and len(fixing) < len(unwanted):
            raise ValueError("too few fixing primes below the proven large-scale bound")
    free = set(special + dummies)
    assigned = {p:n0 % p for p,n0 in zip(fixing,unwanted)}
    cutoff = max(free | set(fixing) | set(small))
    rows = []
    for p in primes:
        if p > cutoff:
            break
        if p in free:
            a = None
        elif p in assigned:
            a = assigned[p]
        elif p <= max(3, n):
            a = 0
        else:
            taken = {v % p for v in points}
            a = next(r for r in range(n+1) if r not in taken)
        rows.append([p,a])
    return dict(cutoff=cutoff, interval=[lo,hi], rows=rows, free_primes=sorted(free),
                points=points, embedded_paths=geometry, vertex_paths=paths, colors=palette,
                rainbow_threshold=threshold, dummy_primes=dummies, scale=scale)


def verify(result):
    """Recompute all survivors and the full pair-incidence graph from the explicit rows."""
    lo,hi = result["interval"]
    rows = result["rows"]
    assert [p for p,_ in rows] == primes_to(result["cutoff"])
    assert dict(rows)[2] == dict(rows)[3] == 0
    live = bytearray([1]) * (hi-lo+1)
    for p,a in rows:
        if a is not None:
            assert 0 <= a < p
            first = (a-lo) % p
            live[first::p] = bytes(len(live[first::p]))
    points = result["points"]
    assert set(points) == {lo+j for j,s in enumerate(live) if s}
    free = result["free_primes"]
    assert free == [p for p,a in rows if a is None]
    assert len(points)-len(free) == result["rainbow_threshold"]
    expected = {p:set() for p in free}
    for labels,vertices in zip(result["vertex_paths"], result["embedded_paths"]):
        for label,a,b in zip(labels,vertices,vertices[1:]):
            expected[result["colors"][label]].add(tuple(sorted((a,b))))
    classes = {}
    for p in free:
        cells = {}
        for i,n in enumerate(points):
            cells.setdefault(n%p,[]).append(i)
        assert max(map(len,cells.values())) <= 2
        got = {tuple(sorted(points[i] for i in ids)) for ids in cells.values() if len(ids)==2}
        assert got == expected[p]
        classes[p] = {sum(1 << i for i in ids) for ids in cells.values()} | {0}
    answer = None
    if len(points) <= 16:
        masks = {0}
        for p in free:
            masks = {x|y for x in masks for y in classes[p]}
        answer = (1 << len(points))-1 in masks
    return dict(cutoff=result["cutoff"], interval=result["interval"], free=free,
                vertices=len(points), fixed_rows=len(rows)-len(free),
                colored_edges=sum(map(len,expected.values())), exact_completion=answer)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", type=Path,
                        help='JSON with "paths" listing named edge colors and "threshold"')
    parser.add_argument("--output", type=Path, help="write the full rows of the constructed instance")
    args = parser.parse_args()
    if args.graph:
        spec = json.loads(args.graph.read_text())
        result = construct(spec["paths"],spec["threshold"])
        if args.output:
            args.output.write_text(json.dumps(result,separators=(",",":"))+"\n")
        print(json.dumps(verify(result),sort_keys=True))
    else:
        paths = [["a","b","a"],["c","d","c"]]
        for k, expected in ((2,True),(3,False)):
            result = construct(paths,k)
            report = verify(result)
            assert report["exact_completion"] is expected
            print(json.dumps(report,sort_keys=True))


if __name__ == "__main__":
    main()

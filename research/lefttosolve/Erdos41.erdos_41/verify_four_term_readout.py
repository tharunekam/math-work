"""Check exact full difference readouts, off-difference row matching and pattern grafts."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement


def is_b3(values):
    triples = list(combinations_with_replacement(values, 3))
    return len({sum(t) for t in triples}) == len(triples)


def check_finite(a):
    ds = {u-v for u in a for v in a}
    size = max(a) + 1
    checks = 0
    for u, v in combinations(a, 2):
        left = {u+d for d in ds} & {v+d for d in ds}
        assert left == set(a) | {u+v-p for p in a}
        for w in a:
            if w != u and w != v:
                assert left & {w+d for d in ds} == set(a)
        checks += 1
    pair_sums = list(combinations_with_replacement(a, 2))
    rows = defaultdict(list)
    for p in pair_sums:
        for n in pair_sums:
            t = sum(p)-sum(n)
            if t not in ds:
                rows[t].append((p, n))
    for t, rr in rows.items():
        for i, (p, n) in enumerate(rr):
            assert set(p).isdisjoint(n)
            for pp, nn in rr[:i]:
                assert set(p).isdisjoint(pp)
                assert set(n).isdisjoint(nn)
        starts = {x for x in ds if x > max(0, t) and x-t in ds}
        assert len(starts) <= 2*len(rr)
        for y in range(size):
            high = [(set(p)|set(n)) for p,n in rr if min(p+n) > y]
            remain = list(high)
            # A finite nonempty support-conflict graph has a vertex of degree at most 3.
            while remain:
                counts = [sum(not s.isdisjoint(q) for q in remain)-1 for s in remain]
                assert min(counts) <= 3
                remain.pop(counts.index(min(counts)))
            assert len(high) >= len(rr)-2*sum(p <= y for p in a)
            checks += 1
    return checks


def main():
    number = 0
    for k in range(2, 6):
        for a in combinations(range(13), k):
            if is_b3(a):
                number += check_finite(a)
    grafts = 0
    for offsets in ((0, 1), (0, 1, 3), (0, 2, 5)):
        a = [1, 10]
        forbidden = {u-v for u in offsets for v in offsets if u != v}
        history = []
        for count in (2, 3, 4):
            q = 10*(max(a)+max(offsets)+1)
            anchors = [q*(2*count+i) for i in range(count)]
            delta = sorted({n+s for n in anchors for s in offsets})
            base = 10*(max(a)+max(delta)+1)
            a = sorted(a+[base*10**i+j for i,d in enumerate(delta) for j in (0,d)])
            assert is_b3(a)
            ds = {u-v for u in a for v in a}
            assert not (ds & forbidden)
            history.extend(anchors)
            assert all(n+s in ds for n in history for s in offsets)
            grafts += 1
    print(f'{number} integer shift/window checks; {grafts} finite pattern grafts '
          'preserve B3, all planted translates and all forbidden single differences')


if __name__ == '__main__':
    main()

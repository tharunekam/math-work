"""Independent triangle-weight replay. Input has 16 incidence masks followed by 16 blank degrees."""
import collections
import functools
import itertools
import sys

@functools.cache
def degree_patterns():
    result = []
    def extend(left, minimum, total, squares, prefix):
        if left == 0:
            if total == -5 and squares == 17:
                result.append(prefix)
            return
        for u in range(minimum, 5):
            if squares + u*u <= 17 and total + left*u <= -5:
                extend(left-1, u, total+u, squares+u*u, prefix + (u,))
    extend(16, -4, 0, 0, ())
    assert len(result) == 13
    return tuple(result)

@functools.cache
def point_choices(pattern, h, b):
    answer = []
    for u in set(pattern):
        other = list(pattern)
        other.remove(u)
        # Enumerate every achievable (incoming degree, signed incoming weight).
        subset = {(0, 0)}
        for signed in other:
            subset |= {(k+1, w+signed) for k,w in subset}
        allowed_q = []
        for q in range(17):
            if b+2*q < 4 or q > 7-b-u:
                continue
            incoming = 9-b-u
            weight = 4*b-13-h-u*(u+1)//2-q
            if (incoming, weight) in subset:
                allowed_q.append(q)
        if allowed_q:
            answer.append((u, tuple(allowed_q)))
    return tuple(answer)

@functools.cache
def outsider_weights(outside, exemptions):
    # dp[(sum r, number of outsiders with r<2)] records all possible signed
    # sums by using bit w+4*sum r. This shift makes every bit index nonnegative.
    dp = {(0,0):1}
    for u in outside:
        step = collections.defaultdict(int)
        for (total,low), bits in dp.items():
            for r in range(4):
                count = low + (r < 2)
                if count <= exemptions:
                    step[total+r,count] |= bits << ((u+4)*r)
        dp = step
    result=collections.defaultdict(int)
    for (total,_),bits in dp.items():
        result[total] |= bits
    return dict(result)

@functools.cache
def triangle_possible(pattern, types, exemptions):
    choices = [point_choices(pattern,h,b) for h,b in types]
    for data in itertools.product(*choices):
        outside = list(pattern)
        us = [entry[0] for entry in data]
        for u in us:
            if u not in outside:
                break
            outside.remove(u)
        else:
            degree = 27 - sum(b for h,b in types) - sum(us)
            if degree < 2*(13-exemptions):
                continue
            bits = outsider_weights(tuple(outside), exemptions).get(degree, 0)
            for qs in itertools.product(*(entry[1] for entry in data)):
                weight = sum(4*b-13-h-u*(u+1)//2-q
                             for (h,b),u,q in zip(types,us,qs))
                shifted = weight + 4*degree
                if shifted >= 0 and (bits >> shifted) & 1:
                    return True
    return False

@functools.cache
def structure(row):
    edges = tuple(tuple(i for i,mask in enumerate(row) if mask & (1<<j))
                  for j in range(5))
    covers = sorted({tuple(sorted(set(selection)))
                     for selection in itertools.product(*edges)},key=lambda c:(len(c),c))
    keep = []
    for cover in covers:
        if not any(set(k)<=set(cover) for k in keep):
            keep.append(cover)
    data = []
    for c in keep:
        triangles = []
        for triple in itertools.combinations((i for i in range(16) if i not in c), 3):
            t=set(triple)
            assert tuple(sorted(triple)) not in edges
            bad=set()
            for edge in edges:
                if len(t.intersection(edge))==2:
                    bad.update(set(edge)-t)
            triangles.append((triple,len(bad)))
        data.append((c,triangles))
    return tuple(data)

def solve(row, degrees):
    types = tuple((m.bit_count(), b) for m,b in zip(row,degrees))
    candidates = [p for p in degree_patterns()
                  if all(point_choices(p,*t) for t in set(types))]
    for cover, triples in structure(row):
        cost=sum(degrees[i]-1 for i in cover)
        assert cost>=13
        if cost!=13:
            continue
        queries={(tuple(sorted(types[i] for i in t)),k) for t,k in triples}
        candidates=[p for p in candidates
                    if any(triangle_possible(p,t,k) for t,k in queries)]
        if not candidates:
            return False
    return bool(candidates)

if __name__ == '__main__':
    total=0
    for line in sys.stdin:
        record=tuple(map(int,line.split()))
        assert len(record) == 32
        assert not solve(record[:16],record[16:]),record
        total+=1
    assert total==4826,total
    print(f"Independent exact integer triangle DP excluded all {total} degree assignments.")

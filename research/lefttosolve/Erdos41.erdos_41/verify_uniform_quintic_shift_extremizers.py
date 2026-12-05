"""Finite checks for the short-matching affine and polynomial-window construction."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from random import Random


def vertices(m, c, u, b):
    return ([c + x for x in b] + [c + u - 2*x + 2*(i+1) for i,x in enumerate(b)]
            + [c + 2*x + 2*b[i-1] - u - (2*i+1) for i,x in enumerate(b)]
            + [c + u - 2*b[-1]])


def E(m):
    return {-2*m, 2*m}


def H(m):
    return {sign*x for x in (1, 2, 2*m-2, 2*m-1, 2*m, 4*m) for sign in (-1, 1)}


def profile(m):
    zero = vertices(m, 0, 0, [0]*m)
    inputs = [[0]*m + [0,0] for _ in range(m+2)]
    for i,row in enumerate(inputs):
        row[i] = 1
    values = [vertices(m, row[m], row[m+1], row[:m]) for row in inputs]
    coeff = [tuple(v[i]-zero[i] for v in values) for i in range(len(zero))]
    assert max(sum(v[j] != 0 for v in coeff) for j in range(m)) <= 5
    assert all(1 <= sum(a != 0 for a in v[:m]) <= 2 for v in coeff)
    count = 0
    for size in (1,2,3):
        groups = defaultdict(list)
        for row in combinations_with_replacement(range(len(coeff)), size):
            key = tuple(map(sum, zip(*(coeff[i] for i in row))))
            value = sum(zero[i] for i in row)
            assert value not in groups[key], (m,size,key,value)
            groups[key].append(value)
            count += 1
        if size < 3:
            shifts = {abs(a-b) for g in groups.values() for a,b in combinations(g,2)}
            expected = E(m) if size == 1 else H(m)
            assert all(d in expected for d in shifts), (m,size,shifts)
        if size == 2:
            unit = sum(sum(x+1 in group for x in group) for group in map(set, groups.values()))
            assert unit == 2*m
    return count


def invariants(values, sizes):
    pairs = {a+b for a,b in combinations_with_replacement(values,2)}
    assert len(pairs) == len(values)*(len(values)+1)//2
    diffs = {a-b for a in values for b in values}
    singles = set().union(*(H(m) for m in sizes))
    singles.update(e+f for m,n in combinations(sizes,2) for e in E(m) for f in E(n))
    assert diffs.isdisjoint(singles)
    assert all(not any(x+h in pairs for x in pairs) for m in sizes for h in E(m))
    return sum((x-1 in pairs) for x in pairs)


def sample():
    rng = Random(614562)
    values = [1,4]
    sizes = [5,9,15,25,39,57,83]
    counts = []
    prior = 0
    invariants(values, sizes)
    for j,m in enumerate(sizes[:3]):
        n = len(values)+3*m+1
        w = 50*n**5
        largest = max(values)
        for attempt in range(50):
            block = vertices(m, rng.randint(largest+10*w,largest+11*w),
                             rng.randint(0,w), [rng.randint(0,w) for _ in range(m)])
            if len(set(block)) < len(block):
                continue
            updated = sorted(values + block)
            assert updated[:len(values)] == values and max(updated) <= largest+20*w
            triples = [sum(t) for t in combinations_with_replacement(updated,3)]
            if len(set(triples)) < len(triples):
                continue
            try:
                unit = invariants(updated, sizes[j+1:])
            except AssertionError:
                continue
            assert prior + 2*m <= unit <= 2*n//3
            counts.append((n,unit))
            prior = unit
            values = updated
            break
        else:
            raise AssertionError("No valid assignment within the finite sample")
    return counts


if __name__ == "__main__":
    cases = sum(profile(m) for m in (5,7,9,11))
    print(f"{cases} affine one-, two-, or three-sum multisets checked.")
    print("Finite polynomial-window extension (size, unit-shift count):", sample())

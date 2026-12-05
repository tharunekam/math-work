"""Check the rank-descent and Sidon neighbor bounds in finite integer circuits."""
from itertools import combinations_with_replacement
from math import isqrt
from random import Random

def sidon_subset(values, rng):
    sample = sorted(values)
    rng.shuffle(sample)
    chosen = []
    old = set()
    for x in sample:
        new = {x + y for y in chosen} | {2*x}
        if new.isdisjoint(old):
            chosen.append(x)
            old.update(new)
    return set(chosen)

def check(seed):
    rng = Random(seed)
    values = [{rng.randint(-15, 15)} for _ in range(5)]
    ops = [None] * len(values)
    for _ in range(16):
        a,b = rng.choices(range(len(values)), k=2)
        op = rng.choice(['join','add'])
        parent = values[a] | values[b] if op == 'join' else {u+v for u in values[a] for v in values[b]}
        values.append(parent)
        ops.append((op,a,b))
    P = values[-1]
    A = sidon_subset(P,rng)
    assert len({u+v for u,v in combinations_with_replacement(A,2)}) == len(A)*(len(A)+1)//2
    for h in range(1, min(len(P),8)+1):
        D = set()
        selected = [sorted(v)[:h] for v in values]
        for idx, gate in enumerate(ops):
            if gate is None:
                continue
            op,a,b = gate
            candidates = selected[a]+selected[b] if op == 'join' else [u+v for u in selected[a] for v in selected[b]]
            D.update(y-z for y in candidates for z in selected[idx] if y>z)
        assert len(D) <= 2 * len(values) * h**3
        for x in sorted(P)[h:]:
            assert sum(x-d in P for d in D) >= h
        counts = [sum(w+d in A for d in D) for w in P]
        assert sum(t*(t-1) for t in counts) <= len(D)*(len(D)-1)
        assert h*(len(A)-h) <= sum(counts) <= len(P)+isqrt(len(P)*len(D)**2)
    assert len(A)**6 <= 6**6 * len(values)**2 * len(P)**5
    return len(P)

if __name__ == '__main__':
    sizes = [check(seed) for seed in range(2500)]
    print(f'{len(sizes)} circuits checked; maximum output size {max(sizes)}')

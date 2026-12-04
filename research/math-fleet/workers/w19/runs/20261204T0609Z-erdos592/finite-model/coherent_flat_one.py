"""Finite-signature coherence suffices for three unequal X profiles, Y=1.

Every word is constructed directly. Pair lengths and terminal clocks may
differ. This is a finite synchronous model theorem, not an online strategy.
"""
from collections import defaultdict
from random import Random
from gluing import verify_profiles


def maximum(values):
    return max(values, default=0)


def signature(x):
    x = tuple(x)
    assert x and all(1 <= h <= 3 for h in x)
    top = max(x)
    first = x.index(top)
    last = max(i for i, h in enumerate(x) if h == top)
    return (top, x[0], x[-1], maximum(x[:first]),
            maximum(x[last+1:]), first != last)


def s_word(xab, xac, xbc, q):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    w = [(0, 3, 0)]
    for j in range(bcn):
        w.append((1, 2, 0 if j == 0 else xbc[j-1]))
        w.append((2, 3 if j == bcn-1 else 2, 0 if j == 0 else 1))
    w.append((1, 3 if q == 0 else 1, xbc[-1]))
    for i in range(1, q+1):
        w.append((0, 3 if i == q else 1, xab[i-1]))
        w.append((1, 3 if i == q else 1, 1))
    if q == 0:
        for j in range(1, acn+1):
            w.append((0, 3 if j == acn else 2, xac[j-1]))
            if j < acn:
                w.append((2, 1, 1))
    else:
        for j in range(1, acn):
            w.append((2, 1, 1))
            w.append((0, 3 if j == acn-1 else 2, xac[j]))
    for j in range(q+1, abn):
        w.append((1, 1, 1))
        w.append((0, 1, xab[j]))
    return tuple(w)


def u_word(xab, xac, xbc, p):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    w = []
    for i in range(p):
        w.append((0, 1, 0 if i == 0 else xab[i-1]))
        w.append((1, 1, 0 if i == 0 else 1))
    w.append((0, 3, 0 if p == 0 else xab[p-1]))
    w.append((1, 3, 0 if p == 0 else 1))
    if p == abn-1:
        for j in range(acn):
            w.append((2, 3 if j == acn-1 else 1, 0 if j == 0 else 1))
            w.append((0, 3 if j == acn-1 else 2, xac[j]))
    else:
        w.append((2, 1, 0))
        for j in range(1, acn):
            w.append((0, 3 if j == acn-1 else 2, xac[j-1]))
            w.append((2, 3 if j == acn-1 else 1, 1))
        for j in range(p+1, abn):
            w.append((1, 1, 1))
            w.append((0, 3 if j == abn-1 else 1, xab[j]))
    for j in range(1, bcn+1):
        w.append((1, 2, xbc[j-1]))
        if j < bcn:
            w.append((2, 2, 1))
    return tuple(w)


def five_word(xab, xac, xbc, a, q, s):
    abn, acn, bcn = map(len, (xab, xac, xbc))
    assert 1 <= a and a+1 < s < abn and 2 <= q < acn
    assert bcn >= 2 and xbc[-1] == 1
    assert maximum(xab[:a]) == xac[0]
    assert maximum(xac[1:q]) == xab[a]
    assert maximum(xab[a+1:s]) == xac[q]
    assert maximum(xac[q+1:]) == xab[s]
    w = [(0, 3, 0)]
    for j in range(bcn-1):
        w.append((1, 2, 0 if j == 0 else xbc[j-1]))
        w.append((2, 3 if j == bcn-2 else 2, 0 if j == 0 else 1))
    w.append((1, 1, xbc[bcn-2]))
    for i in range(1, a+1):
        w.append((0, 3 if i == a else 1, xab[i-1]))
        w.append((1, 3 if i == a else 1, 1))
    for j in range(1, q):
        w.append((2, 1, 1))
        w.append((0, 3 if j == q-1 else 2, xac[j]))
    w.append((2, 3, 1))
    w.append((1, 1, 1))
    for i in range(a+1, s):
        w.append((0, 3 if i == s-1 else 1, xab[i]))
        w.append((1, 3 if i == s-1 else 1, 1))
    for j in range(q+1, acn):
        w.append((2, 1, 1))
        w.append((0, 3 if j == acn-1 else 2, xac[j]))
    for j in range(s+1, abn):
        w.append((1, 1, 1))
        w.append((0, 1, xab[j]))
    return tuple(w)


def coherent_schedule(xab, xac, xbc):
    xab, xac, xbc = map(tuple, (xab, xac, xbc))
    sig = signature(xab)
    assert signature(xac) == sig == signature(xbc)
    top, first, last, before, after, multiple = sig
    if before <= first:
        q = xab.index(top)
        w = s_word(xab, xac, xbc, q)
        branch = 'S with unequal pair lengths'
    elif after <= last:
        p = max(i for i, h in enumerate(xab) if h == top)
        w = u_word(xab, xac, xbc, p)
        branch = 'U with unequal pair lengths'
    else:
        assert top == 3 and first == last == 1 and before == after == 2
        a = xab.index(2)
        q = xac.index(3)
        r = max(xac[q+1:])
        if r == 3:
            assert multiple
            s = max(i for i, h in enumerate(xab) if h == 3)
        else:
            assert r == 2 and not multiple
            last_three_ab = max(i for i, h in enumerate(xab) if h == 3)
            s = max(i for i in range(last_three_ab+1, len(xab)) if xab[i] == 2)
        w = five_word(xab, xac, xbc, a, q, s)
        branch = 'five phases with unequal pair lengths'
    profiles = tuple((x, (1,)*(len(x)-1)) for x in (xab, xac, xbc))
    verify_profiles(profiles, 3, w)
    return w, branch


def self_check():
    fixtures = [
        ((2,3,1), (2,1,2,3,1,1), (2,2,3,1)),
        ((1,2,3,2), (1,1,2,3,1,2), (1,2,1,3,2,2)),
        ((1,2,3,2,1), (1,1,2,1,2,3,1,2,1,1), (1,2,1,3,2,2,1)),
        ((1,2,3,1,3,2,1), (1,2,1,3,2,3,2,1), (1,1,2,3,3,2,1)),
        ((1,1,1,1,1,2,3,2,1), (1,2,3,2,1), (1,2,3,2,1))]
    branches = defaultdict(int)
    for xs in fixtures:
        _, branch = coherent_schedule(*xs)
        branches[branch] += 1
    rng = Random(5921904)
    groups = defaultdict(list)
    for _ in range(800):
        word = tuple(rng.randint(1,3) for _ in range(rng.randint(1,70)))
        groups[signature(word)].append(word)
    checked = 0
    unequal = 0
    for words in groups.values():
        if len(words) < 3:
            continue
        for _ in range(3):
            xs = rng.sample(words, 3)
            _, branch = coherent_schedule(*xs)
            branches[branch] += 1
            checked += 1
            unequal += len(set(map(len,xs))) > 1
    return {'hand_fixtures_verified':len(fixtures),
            'further_direct_certificates_verified':checked,
            'unequal_length_triples':unequal,
            'branches':dict(branches),'target_schedule_search_used':False}


if __name__ == '__main__':
    import json
    print(json.dumps(self_check()))

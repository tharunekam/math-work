"""Exact finite checks for subfield deletion graphs; no external packages."""
from collections import Counter
import hashlib, json
from pathlib import Path


def check(m, modulus, k, reverse=False):
    q, s = 1 << m, 1 << k
    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            y >>= 1
            x <<= 1
            if x & q:
                x ^= modulus
        return z
    M = [tuple(mul(x, y) for y in range(q)) for x in range(q)]
    assert all(len(set(M[x])) == q for x in range(1, q))
    def power(x, n):
        y = 1
        while n:
            if n & 1:
                y = M[y][x]
            x = M[x][x]
            n >>= 1
        return y
    inv = [0] + [power(x, q-2) for x in range(1, q)]
    assert all(M[x][inv[x]] == 1 for x in range(1, q))
    S = [x for x in range(q) if power(x, s) == x]
    assert len(S) == s and all(x ^ y in S and M[x][y] in S for x in S for y in S)
    # affine (1,x,y) encoded x*q+y; infinity (0,1,t) encoded q*q+t;
    # infinity (0,0,1) encoded q*q+q.
    def direction(x, y):
        assert x or y
        return q*q + (M[y][inv[x]] if x else q)
    B = {x*q+y for x in S for y in S if x or y}
    directions = {direction(*divmod(v,q)) for v in B}
    assert len(directions) == s+1
    b = len(B)
    infinity = set(range(q*q,q*q+q+1))
    missing = set(sorted(infinity-directions, reverse=reverse)[:b])
    A = infinity-missing
    D = {0} | A | B
    assert len(missing) == b and len(D) == q+2
    def neighbors(v):
        if v == 0:
            return list(range(q*q,q*q+q+1))
        if v >= q*q:
            t = v-q*q
            return [x*q+M[t][x] for x in range(q)] if t < q else list(range(q))
        x,y = divmod(v,q)
        if x:
            aff = [u*q+M[inv[x]][1^M[y][u]] for u in range(q)]
        else:
            aff = [inv[y]*q+w for w in range(q)]
        return aff+[direction(x,y)]
    full_n = q*q+q+1
    removed = [0]*full_n
    internal = 0
    for v in D:
        ns = neighbors(v)
        assert len(ns) == (q if v >= q*q else q+1)
        assert len(set(ns)) == len(ns) and v not in ns
        for w in ns:
            removed[w] += 1
            internal += w in D
    hist = Counter((q if v >= q*q else q+1)-removed[v] for v in range(full_n) if v not in D)
    N = q*q-1
    expected = {q-1:b*(q-s-b+1), q+1:b*(q-1-b)}
    expected[q] = N-sum(expected.values())
    assert dict(hist) == {j:n for j,n in expected.items() if n}
    assert internal == 2*(len(A)+b+s*b//2)
    gain = (sum(j*n for j,n in hist.items())-q*N)//2
    assert gain == (s-2)*b//2
    # Independent pair-count check at small orders: no two distinct
    # vertices have two common surviving neighbors. Enumerate all 2-paths
    # (one byte per ordered endpoint pair, with an arbitrary fixed ordering).
    pairs = None
    if q <= 64:
        V = [v for v in range(full_n) if v not in D]
        ix = {v:i for i,v in enumerate(V)}
        seen = bytearray(N*N)
        pairs = 0
        direct_hist = Counter()
        for v in V:
            ns = sorted(ix[w] for w in neighbors(v) if w not in D)
            direct_hist[len(ns)] += 1
            for i,u in enumerate(ns):
                off = u*N
                for w in ns[i+1:]:
                    j = off+w
                    assert seen[j] == 0
                    seen[j] = 1
                    pairs += 1
        assert direct_hist == hist
        assert pairs == sum(n*j*(j-1)//2 for j,n in hist.items())
    return dict(q=q,s=s,modulus=modulus,reverse=reverse,vertices=N,deleted=len(D),subfield_nonzero_vectors=b,deleted_absolute=len(A),deleted_internal_edges=internal//2,degree_histogram=dict(sorted(hist.items())),edge_gain_over_q_regular=gain,distinct_two_paths_checked=pairs,scope='all retained degrees; all two-paths if count supplied')

if __name__ == '__main__':
    cases = [(3,0b1011,1,False),(6,0b1000011,2,False),(6,0b1000011,2,True),(8,0x11b,2,False),(9,0x211,3,False)]
    print(json.dumps({'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'cases':[check(*case) for case in cases]},indent=2,sort_keys=True))

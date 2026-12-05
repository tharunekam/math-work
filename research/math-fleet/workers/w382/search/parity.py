"""The parity presentation of four-term progression constraints on [0,2n)."""
from itertools import combinations


def linear_progressions(length):
    return {(a, a+d, a+2*d, a+3*d) for d in range(1, (length-1)//3+1)
            for a in range(length-3*d)}


def parity_families(n):
    internal = sorted(linear_progressions(n))
    left = [(i, i+r, i+2*r+1, i+3*r+1) for r in range(n) for i in range(n) if i+3*r+1 < n]
    right = [(i, i+r+1, i+2*r+1, i+3*r+2) for r in range(n) for i in range(n) if i+3*r+2 < n]
    return internal, left, right


def bits(indices):
    return sum(1 << i for i in indices)


def conflict_edges(even_mask, n):
    _, left, right = parity_families(n)
    out = {(b, d) for a, b, c, d in left if (even_mask & bits((a,c))) == bits((a,c))}
    out.update((a,c) for a,b,c,d in right if (even_mask & bits((b,d))) == bits((b,d)))
    return out


def merge(e, o, n):
    return bits([2*i for i in range(n) if e >> i & 1] + [2*i+1 for i in range(n) if o >> i & 1])


def audit(n):
    internal,left,right = parity_families(n)
    families = [{tuple(2*x+parity for x in row) for row in internal} for parity in [0,1]]
    families += [{(2*a,2*b+1,2*c,2*d+1) for a,b,c,d in left},
                 {(2*a+1,2*b,2*c+1,2*d) for a,b,c,d in right}]
    assert not any(a & b for a,b in combinations(families,2))
    assert set.union(*families) == linear_progressions(2*n)
    return list(map(len,families))


def exhaustive(n):
    from itertools import product
    external = tuple(map(bits,linear_progressions(2*n)))
    internal = tuple(map(bits,linear_progressions(n)))
    rev = [bits([n-1-i for i in range(n) if x >> i & 1]) for x in range(1<<n)]
    ok = [all(r & m != r for r in internal) for m in range(1<<n)]
    evs = [merge(m,0,n) for m in range(1<<n)]
    ods = [merge(0,m,n) for m in range(1<<n)]
    matches = 0
    for e in range(1<<n):
        graph = conflict_edges(e,n)
        assert all(u%2 != v%2 for u,v in graph)
        edges = tuple(map(bits,graph))
        for o in range(1<<n):
            full = evs[e] | ods[o]
            left = all(r & full != r for r in external)
            right = ok[e] and ok[o] and all((r & o)!=r for r in edges)
            assert left == right
            assert full.bit_count() == e.bit_count() + o.bit_count()
            assert left == all(r & (evs[rev[o]]|ods[rev[e]]) != r for r in external)
            matches += left
    return {'masks':1<<(2*n),'four_ap_free':matches}


if __name__ == '__main__':
    import json
    output = {'length90_by_parity':audit(45), 'independent_exhaustive':{}}
    for n in range(10):
        audit(n)
        output['independent_exhaustive'][2*n] = exhaustive(n)
    print(json.dumps(output,indent=2))

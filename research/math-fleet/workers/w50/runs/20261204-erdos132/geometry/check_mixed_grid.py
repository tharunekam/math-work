"""Exact closed census for the mixed 24-ray Erdős 132 case. Run with Python 3.10+."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
import json
from check_grid_amplitudes import CELLS, FREQ, amplitudes, dot, gen, sqrt_rational

ORIGIN = (0, 0, F(1))
PRODUCT_OFFSETS = [(3,0),(F(3,2),0),(1,0),(F(3,4),0),(2,-1),(2,1),(6,-3),(6,3)]

@lru_cache(None)
def cell_dot(left, right):
    return dot(gen(*left), gen(*right))

def norm(site):
    a, b, t = site
    return 2**a * 3**b * t**2

@lru_cache(None)
def distance(left, right):
    a, b = cell_dot(left[:2], right[:2])
    k = -2 * left[2] * right[2]
    return norm(left) + norm(right) + k*a, k*b

@lru_cache(None)
def dominates(diameter, length):
    # Nonnegative in both real embeddings iff u >= sqrt(3)*abs(v).
    u = diameter[0] - length[0]
    v = diameter[1] - length[1]
    return u >= 0 and u*u >= 3*v*v

@lru_cache(None)
def normalized_stars():
    neighborhoods = defaultdict(set)
    for cell in CELLS:
        if 0 in cell:
            continue
        for t in amplitudes((0,0), cell):
            p = (*cell, t)
            neighborhoods[distance(ORIGIN,p)].add(p)
    return {d: partners for d,partners in neighborhoods.items() if len(partners) >= 3}

@lru_cache(None)
def chart(d):
    c = abs(d[1])
    f = d[0]/c
    possible = set()
    for product, offset in PRODUCT_OFFSETS:
        root = sqrt_rational((f+offset)**2 - 4*product)
        if root is None:
            continue
        for squared in (c*(f+offset-root)/2, c*(f+offset+root)/2):
            if squared <= 0:
                continue
            for a,b in CELLS:
                t = sqrt_rational(squared/(2**a*3**b))
                if t:
                    possible.update(((a,b,t),(a,b,-t)))
    partners = defaultdict(set)
    for p,q in combinations(sorted(possible),2):
        if distance(p,q) == d:
            partners[p].add(q)
            partners[q].add(p)
    assert partners[ORIGIN] == normalized_stars()[d]
    sites = sorted(partners)
    ids = {p:i for i,p in enumerate(sites)}
    edges = [sum(1 << ids[q] for q in partners[p]) for p in sites]
    lengths = [(i,j,distance(sites[i],sites[j])) for i,j in combinations(range(len(sites)),2)]
    return sites, ids[ORIGIN], edges, lengths

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit

def bounded_chart(d, slopes, maximize):
    sites, anchor, edges, lengths = chart(d)
    full = (1 << len(sites))-1
    def available(q):
        return q[1] == 0 or q[0]/abs(q[1]) in slopes
    modes = [None] + sorted({q for _,_,q in lengths if not available(q)})
    stars = [sum(1 << j for j in (anchor,*triple)) for triple in combinations(bits(edges[anchor]),3)]
    @lru_cache(None)
    def edge_count(mask):
        return sum((edges[i] & mask).bit_count() for i in bits(mask))//2
    @lru_cache(None)
    def core(mask):
        while True:
            smaller = sum(1 << i for i in bits(mask) if (edges[i] & mask).bit_count() >= 2)
            if smaller == mask:
                return mask
            mask = smaller
    best = states = 0
    for diameter in modes:
        allowed = [full] * len(sites)
        for i,j,q in lengths:
            ok = available(q) if diameter is None else (available(q) or q == diameter) and dominates(diameter,q)
            if not ok:
                allowed[i] ^= 1 << j
                allowed[j] ^= 1 << i
        for star in stars:
            mask = full
            for i in bits(star):
                mask &= allowed[i]
            if star & ~mask:
                continue
            seen = set()
            def visit(mask):
                nonlocal best, states
                if mask in seen:
                    return
                seen.add(mask)
                states += 1
                viable = core(mask)
                if (star & ~viable) or edge_count(viable) <= viable.bit_count():
                    return
                # Core-only is valid for existence. Retain ALL vertices when
                # bounding multiplicity: deleted leaves could still carry edges.
                if not maximize:
                    mask = viable
                if edge_count(mask) <= best:
                    return
                count, i = max(((mask & ~allowed[i]).bit_count(),i) for i in bits(mask))
                if count == 0:
                    best = edge_count(mask)
                    return
                j = max(bits(mask & ~allowed[i]), key=lambda v:(mask & ~allowed[v]).bit_count())
                assert not ((1 << i | 1 << j) & star)
                visit(mask ^ (1 << i))
                if maximize or not best:
                    visit(mask ^ (1 << j))
            visit(mask)
            if best and not maximize:
                return {'possible':True,'branches':states}
    return {'possible':bool(best),'branches':states,**({'edge_upper_bound':best} if maximize else {})}

def solve():
    positive = sorted(d for d in normalized_stars() if d[1]>0)
    assert len(positive)==8
    active = set(FREQ)
    rounds = []
    for expected in ({F(2),F(4)},{F(2)},{F(2)}):
        entries=[]; survivors=set()
        for d in positive:
            f = d[0]/d[1]
            if f not in active:
                continue
            result=bounded_chart(d,active,False)
            sites,_,edges,_=chart(d)
            entries.append({'distance':list(map(str,d)),'vertices':len(sites),
                            'edges':sum(m.bit_count() for m in edges)//2,**result})
            if result['possible']:
                survivors.add(f)
        assert survivors == expected
        rounds.append({'input':sorted(map(str,active)),'cases':entries,'survivors':sorted(map(str,survivors))})
        active=survivors
    bounds=[]
    for d in positive:
        if d[0]/d[1] in active:
            result=bounded_chart(d,active,True)
            assert result['edge_upper_bound']==8
            bounds.append({'distance':list(map(str,d)),**result})
    return {'initial_normalized_positive_cases':len(positive),'rounds':rounds,'final':bounds}

if __name__ == '__main__':
    print(json.dumps(solve(),indent=2))

"""Exact finite pole reconstruction for arbitrary fixed signed bridge centers."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations

from reciprocal_obstruction import BULK, is_zero_function


def residues(edges):
    table = Counter()
    for a,b in edges:
        if min(a,b) >= 0:
            table[Q(a+b,2)] += Q(1,2*(b-a))
        else:
            u,r,s = (a,-b,1) if b < 0 else (b,-a,-1)
            assert u >= 0 and r > 0
            table[u+r] += Q(s,2*r)
            table[u-r] -= Q(s,2*r)
    return {p:v for p,v in table.items() if v}


def arc(center, radius):
    u,s = center
    return (u,-radius) if s == 1 else (-radius,u)


def consistent(edges):
    arc_set = set(edges)
    return (len({a for a,b in edges}) == len(edges) == len({b for a,b in edges})
            and not any((b,a) in arc_set for a,b in edges))


def pole_subsets(centers, p, need, upper):
    possible = []
    for c in centers:
        u,s = c
        radius = abs(p-u)
        if radius and radius.denominator == 1 and (upper is None or u+radius <= upper):
            possible.append((c,int(radius),Q(s,2*(p-u))))
    choices = []
    for k in range(1,len(possible)+1):
        for subset in combinations(possible,k):
            if sum(v for _,_,v in subset) == need:
                choices.append(tuple((c,r) for c,r,_ in subset))
    return choices


def zero_packet_choices(centers, upper):
    """Enumerate a highest-pole group of any nonempty zero-cost remainder."""
    from sympy import Poly, Symbol

    if sum(s for u,s in centers) or sum(s*u for u,s in centers):
        return
    x = Symbol('x')
    for k in range(3,len(centers)+1):
        for subset in combinations(centers,k):
            if len({u for u,s in subset}) < k or len({s for _,s in subset}) < 2:
                continue
            denom = Poly(1,x)
            for u,_ in subset:
                denom *= Poly(x-u,x)
            numerator = sum(s*denom.exquo(Poly(x-u,x)) for u,s in subset)
            assert not numerator.is_zero
            for root in numerator.ground_roots():
                if not root.is_Integer:
                    continue
                m = int(root)
                if m <= max(u for u,s in centers) or (upper is not None and m > upper):
                    continue
                yield tuple((c,m-c[0]) for c in subset), m-1


def reconstruct(known, centers, upper=None):
    """All extensions with distinct in/out ports, no digon, and exact zero cost."""
    if not consistent(known):
        return
    pending = residues(known)
    if not centers:
        if not pending and (not known or is_zero_function(known)):
            yield []
        return
    if pending:
        choices = None
        for p,current in pending.items():
            options = pole_subsets(centers,Q(p),-current,upper)
            if not options:
                return
            if choices is None or len(options)<len(choices):
                choices = options
        next_steps = ((selection,upper) for selection in choices)
    else:
        next_steps = zero_packet_choices(centers,upper)
    for selection,new_upper in next_steps:
        fixed = {c for c,r in selection}
        chosen = [arc(c,r) for c,r in selection]
        rest = [c for c in centers if c not in fixed]
        for tail in reconstruct(known+chosen,rest,new_upper):
            yield chosen+tail


def verified_cap(C, edges, source, sink):
    if not edges or not consistent(edges) or any(max(a,b)<0 for a,b in edges):
        return False
    roof = C+5
    if max(max(e) for e in edges) > roof or (source is not None and source == sink):
        return False
    # Every finite cycle is visible below cutoff. In the deep tail all arcs and
    # their inverses are periodic modulo eight. The residue cycles have lengths
    # 2,4,2 and nonzero net displacements 16,24,-48, up to cyclic relabeling.
    # Above T+8D one can therefore follow a directed cycle forever farther up
    # in its forward or backward direction without leaving the pure tail.
    jump = max(abs(a-b) for a,b in BULK)
    T = max(roof+1,C-min(min(e) for e in BULK))
    cutoff = T + 8*jump
    drift = {(C-a)%8:a-b for a,b in BULK}
    for r in range(8):
        v = r
        for _ in range(8):
            v += drift[v%8]
        assert v%8 == r and v != r
    all_edges = list(edges)
    for j in range((cutoff-C+max(max(e) for e in BULK))//8+1):
        for a,b in BULK:
            x,y = C+8*j-a,C+8*j-b
            if max(x,y)<cutoff:
                all_edges.append((x,y))
    successors = dict(all_edges)
    dests = {b for a,b in all_edges}
    if len(successors) != len(all_edges) or len(dests) != len(all_edges):
        return False
    highs = set(range(roof+1))
    if highs-set(successors) != ({sink} if sink is not None else set()):
        return False
    if highs-dests != ({source} if source is not None else set()):
        return False
    seen = set()
    for start in successors:
        path = set()
        v = start
        while v in successors and v not in seen:
            seen.add(v)
            path.add(v)
            v = successors[v]
        if v in path:
            return False
    return not residues(edges) and is_zero_function(edges)


def cap_candidates(C, known, forwards, reverses, source, sink):
    centers = [(u,1) for u in forwards]+[(u,-1) for u in reverses]
    assert len(centers) == len(set(centers))
    for extra in reconstruct(known,centers):
        full = known+extra
        if verified_cap(C,full,source,sink):
            yield full

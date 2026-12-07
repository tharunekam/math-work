"""Exact tree-structured bound with compressed prime-power coordinate states."""
from collections import defaultdict
from fractions import Fraction


def tree_upper_compressed(rays, tree):
    """Count assignments avoiding all unary factors and the selected binary factors."""
    nodes = sorted({p for edge in tree for p in edge})
    neighbors = {p: [] for p in nodes}
    edges = {tuple(sorted(edge)): 0 for edge in tree}
    for p, q in edges:
        neighbors[p].append(q)
        neighbors[q].append(p)
    local = {p: {} for p in nodes}

    def record(row, bit, forbidden):
        p, h, a, b, c = row
        key = h, a, b, c
        previous, banned = local[p].get(key, (0, False))
        local[p][key] = previous | bit, banned or forbidden

    nbits = 0
    for ray in rays:
        if not ray:
            return Fraction(0)
        if len(ray) == 1:
            record(ray[0], 0, True)
        elif len(ray) == 2:
            edge = tuple(sorted(v[0] for v in ray))
            if edge in edges:
                bit = 1 << nbits
                nbits += 1
                edges[edge] |= bit
                for row in ray:
                    record(row, bit, False)

    histograms = {}
    denominator = 1
    for p in nodes:
        entries = [(*key, bit, forbidden)
                   for key, (bit, forbidden) in local[p].items()]
        period = max((r[0] for r in entries), default=1)
        counts = defaultdict(int)

        def visit(s, x, y, bits, candidates):
            pending = []
            for r in candidates:
                h, a, b, c, bit, forbidden = r
                if (a*x+b*y-c) % min(s,h):
                    continue
                if h > s:
                    pending.append(r)
                elif forbidden:
                    return
                else:
                    bits |= bit
            if not pending:
                counts[bits] += (period//s)**2
                return
            for i in range(p):
                for j in range(p):
                    visit(s*p, x+i*s, y+j*s, bits, pending)

        visit(1, 0, 0, 0, entries)
        if not counts:
            return Fraction(0)
        histograms[p] = counts
        denominator *= period**2

    def subtree(p, parent, parent_bits):
        children = []
        for q in neighbors[p]:
            if q == parent:
                continue
            bits = edges[tuple(sorted((p,q)))]
            children.append((bits,subtree(q,p,bits),{}))
        table = defaultdict(int)
        for signature,multiplicity in histograms[p].items():
            weight = multiplicity
            for bits,child,cache in children:
                restricted = bits & signature
                if restricted not in cache:
                    cache[restricted] = sum(v for k,v in child.items()
                                            if not k & restricted)
                weight *= cache[restricted]
                if not weight:
                    break
            if weight:
                table[signature & parent_bits] += weight
        return table

    return Fraction(subtree(nodes[0],None,0).get(0,0),denominator)

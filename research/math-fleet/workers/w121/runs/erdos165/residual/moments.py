"""Exact integer verification of the residual moment recurrence at every independent-set level."""
import json
from collections import Counter
from enumerate import triangle_free_graphs


def certificate(neighbors, audit):
    n = len(neighbors)
    full = (1 << n) - 1
    # Tuples count prefixes, total residual order, squared order and ordered residual edges.
    levels = [[0, 0, 0, 0] for _ in range(n + 1)]

    def visit(size, residual, choices):
        row = levels[size]
        order = residual.bit_count()
        row[0] += 1
        row[1] += order
        row[2] += order * order
        residual_edges = 0
        active = residual
        while active:
            bit = active & -active
            active ^= bit
            residual_edges += (residual & neighbors[bit.bit_length() - 1]).bit_count()
        row[3] += residual_edges
        while choices:
            bit = choices & -choices
            choices ^= bit
            successor = residual & ~bit & ~neighbors[bit.bit_length() - 1]
            visit(size + 1, successor, choices & successor)

    visit(0, full, full)
    alpha = max(s for s, row in enumerate(levels) if row[0])
    for s in range(alpha):
        count, rsum, rsq, ordered = levels[s]
        next_count, next_rsum, _, _ = levels[s + 1]
        assert rsum == (s + 1) * next_count
        assert rsq - rsum - ordered == (s + 1) * next_rsum
        assert count * rsq >= rsum * rsum
        assert (alpha - s) * rsum >= ordered
        audit['nonterminal_levels'] += 1
        if count * rsq > rsum * rsum:
            audit['positive_variance_levels'] += 1
        if (alpha - s) * rsum > ordered:
            audit['positive_degree_deficiency_levels'] += 1
    assert levels[alpha][1] == 0
    audit['graphs'] += 1


if __name__ == '__main__':
    reports = {}
    for n in range(8):
        counts = Counter()
        for neighbors in triangle_free_graphs(n):
            certificate(neighbors, counts)
        reports[n] = dict(counts)
    print(json.dumps(reports, indent=2))

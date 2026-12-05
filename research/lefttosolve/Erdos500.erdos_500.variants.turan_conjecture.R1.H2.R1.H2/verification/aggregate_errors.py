"""Exhaust all labelled 3-graphs, partitions and representative tuples through order five."""
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import json


def partitions(n):
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for label in range(2 + max(prefix, default=-1)):
            yield prefix + (label,)


def mask_sums(weights):
    results = [0]
    for weight in weights:
        results += [weight + v for v in results]
    return results


def mask_unions(weights):
    results = [0]
    for weight in weights:
        results += [weight | v for v in results]
    return results


def run(n):
    vertices = range(n)
    triples = list(combinations(vertices, 3))
    triple_index = {e: i for i, e in enumerate(triples)}
    ordered = list(product(vertices, repeat=3))
    bits = [0] * len(triples)
    for j, t in enumerate(ordered):
        e = tuple(sorted(t))
        if e in triple_index:
            bits[triple_index[e]] |= 1 << j
    graph_bits = mask_unions(bits)
    count = dict(partitions=0, representative_draws=0, graph_partition_pairs=0,
                 pointwise_draws=0, six_to_one=0, distinct_cell_triangles=0,
                 exact_expectations=0, mean_edit_bounds=0, repeated_label_bounds=0)
    for c in partitions(n):
        count['partitions'] += 1
        labels = range(1 + max(c, default=-1))
        fibers = [tuple(x for x in vertices if c[x] == i) for i in labels]
        distinct = {p: 0 for p in product(labels, repeat=3) if len(set(p)) == 3}
        for j, t in enumerate(ordered):
            p = tuple(c[x] for x in t)
            if p in distinct:
                distinct[p] |= 1 << j
        distinct_mask = sum(distinct.values())
        repeated = n**3 - distinct_mask.bit_count()
        cap = 3 * n**2 * max(map(len, fibers), default=0)
        assert repeated <= cap
        count['repeated_label_bounds'] += 1
        # A real-valued, asymmetric ordered table, stored in quarter units.
        q = {p: (p[0] + 2*p[1] + 3*p[2] + n) % 5 for p in distinct}
        base = sum(q[p] * cell.bit_count() for p, cell in distinct.items())
        raw = [base + sum((4-2*q[p]) * (G & cell).bit_count() for p, cell in distinct.items())
               for G in graph_bits]
        total_sample = [0] * len(graph_bits)
        total_edit = [0] * len(graph_bits)
        choices = 0
        for r in product(*fibers):
            choices += 1
            count['representative_draws'] += 1
            pull_contrib = [0] * len(triples)
            sampled_contrib = [0] * len(triples)
            for a, t in enumerate(triples):
                e = tuple(sorted(r[c[x]] for x in t))
                if e in triple_index:
                    pull_contrib[triple_index[e]] |= 1 << a
            for p, cell in distinct.items():
                e = tuple(sorted(r[i] for i in p))
                sampled_contrib[triple_index[e]] += (4-2*q[p]) * cell.bit_count()
            sampled_offset = mask_sums(sampled_contrib)
            pulls = mask_unions(pull_contrib)
            for g, G in enumerate(graph_bits):
                edit = (g ^ pulls[g]).bit_count()
                diff = G ^ graph_bits[pulls[g]]
                assert diff.bit_count() == 6 * edit
                sampled = base + sampled_offset[g]
                assert 4 * (diff & distinct_mask).bit_count() <= raw[g] + sampled
                assert 24 * edit <= raw[g] + sampled + 4 * repeated
                total_sample[g] += sampled
                total_edit[g] += edit
            count['pointwise_draws'] += len(graph_bits)
            count['six_to_one'] += len(graph_bits)
            count['distinct_cell_triangles'] += len(graph_bits)
        for g in range(len(graph_bits)):
            assert total_sample[g] == choices * raw[g]
            assert 24 * total_edit[g] <= choices * (2*raw[g] + 4*cap)
        for key in ('graph_partition_pairs', 'exact_expectations', 'mean_edit_bounds'):
            count[key] += len(graph_bits)
    return count


if __name__ == '__main__':
    by_n = {str(n): run(n) for n in range(6)}
    totals = {key: sum(d[key] for d in by_n.values()) for key in by_n['0']}
    result = {'scope': 'All labelled 3-graphs, all set partitions, every simultaneous representative tuple, 0..5 vertices',
              'table': 'quarter-valued asymmetric array on ordered distinct-label cells',
              'by_vertices': by_n, 'totals': totals}
    target = Path(__file__).with_suffix('.json')
    data = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    target.write_bytes(data)
    print(sha256(data).hexdigest(), totals)

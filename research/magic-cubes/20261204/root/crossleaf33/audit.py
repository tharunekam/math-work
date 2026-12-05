"""Check CP33 using independent wedge classification and 2-core path counting."""
import argparse
import json
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from search import ROOT, NEW_PIVOT, build
from verify_graph import rational_cube_root


def verify_graph_counts(graph, published, new_pivots):
    core = [set(row) for row in graph.neighbors]
    leaves = deque(i for i,row in enumerate(core) if len(row) < 2)
    while leaves:
        i = leaves.popleft()
        while core[i]:
            j = core[i].pop()
            core[j].remove(i)
            if len(core[j]) == 1:
                leaves.append(j)
    # Each four-cycle has exactly two opposite vertex pairs. Count them both.
    pairs = Counter()
    for row in core:
        for u, v in combinations(sorted(row), 2):
            pairs[u,v] += 1
    doubled_cycles = sum(n*(n-1)//2 for n in pairs.values())
    assert doubled_cycles == 2*published['all_four_cycles']

    crosses = []
    positive = nonpositive = 0
    for i, row in enumerate(graph.neighbors):
        if new_pivots:
            if NEW_PIVOT not in row.values():
                continue
        elif len(set(row.values())) < 2:
            continue
        for (a,m), (b,n) in combinations(row.items(), 2):
            if new_pivots:
                if NEW_PIVOT not in (m,n):
                    continue
            elif m & n:
                continue
            x = Fraction(*graph.ratios[a])
            y = Fraction(*graph.ratios[b])
            radicand = x**3+y**3-1
            if radicand <= 0:
                nonpositive += 1
            else:
                positive += 1
                if rational_cube_root(radicand) is not None:
                    crosses.append([i,a,b])
    assert positive + nonpositive == published['cross_wedges']
    assert nonpositive == published['cross_nonpositive']
    assert len(crosses) == len(published['cross_positive_cube_closures'])
    return {'core_vertices':sum(bool(row) for row in core),
            'core_edges':sum(map(len,core))//2,
            'core_endpoint_pairs':len(pairs),
            'core_pairs_with_multiple_common_neighbors':sum(v>1 for v in pairs.values()),
            'four_cycles_counted_twice':doubled_cycles,
            'positive_radicands':positive, 'nonpositive_radicands':nonpositive,
            'positive_cube_closures':len(crosses)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--complete-leaf-pivots', action='store_true')
    options = parser.parse_args()
    filename = 'pivots.json' if options.complete_leaf_pivots else 'results.json'
    result = json.loads(Path(__file__).with_name(filename).read_bytes())
    report = verify_graph_counts(build(options.complete_leaf_pivots),result,options.complete_leaf_pivots)
    archive = set((ROOT/'edges-3000.tsv').read_bytes().splitlines()[1:])
    report['archive_nested_counts'] = {}
    for h in (25,200,1000,3000):
        rows = (ROOT/f'edges-{h}.tsv').read_bytes().splitlines()[1:]
        assert len(rows)==len(set(rows)) and set(rows)<=archive
        report['archive_nested_counts'][h] = len(rows)
    print(json.dumps(report,indent=2))

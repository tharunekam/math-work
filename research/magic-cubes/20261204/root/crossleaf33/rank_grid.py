"""Join third-direction and bounded-denominator points to the full CP33 graph."""
import argparse
import hashlib
import json
from itertools import combinations
from pathlib import Path

from search import LEAF, NEW_PIVOT, build, positive_representations

HERE = Path(__file__).resolve().parent
POINTS = HERE/'rank/points.json'


def extend(bound):
    graph = build(new_pivots=True)
    # Move previously added leaf pivots to their underlying family, reserving
    # the expansion flag for edges absent before the printed rank-three search.
    for neighbors in graph.neighbors:
        for vertex,mask in neighbors.items():
            if mask == NEW_PIVOT:
                neighbors[vertex] = LEAF
    record = json.loads(POINTS.read_bytes())
    summaries = []
    for row in record['twists']:
        twist = row['twist']
        points = set()
        for x,y,z in row['points']:
            assert x**3+y**3 == twist*z**3 and z>0
            if x*y < 0:
                points.add((max(x,y),-min(x,y),z))
        bounded = len(points)
        certificate = row['rank_three']
        box_count = 0
        if certificate:
            basis = [tuple(p) for p in certificate['basis']]
            box = set(positive_representations(basis,twist,bound))
            box_count = len(box)
            points.update(box)
        n = 0
        for (u,v,c),(s,t,d) in combinations(sorted(points),2):
            quartet = (u*d,v*d,s*c,t*c)
            if len(set(quartet)) == 4:
                graph.quartet(*quartet,NEW_PIVOT)
                n += 1
        summaries.append({'twist':twist, 'bounded_positive':bounded,
                          'coefficient_box_positive':box_count, 'union_positive':len(points),
                          'nondegenerate_quartets':n})
    return graph, summaries


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound',type=int,default=2)
    parser.add_argument('--audit',action='store_true')
    args = parser.parse_args()
    if args.bound < 1:
        parser.error('bound must be positive')
    graph, families = extend(args.bound)
    if args.audit:
        from audit import verify_graph_counts
        previously = json.loads((HERE/f'rank-grid-{args.bound}.json').read_bytes())
        report = verify_graph_counts(graph,previously['graph'],True)
    else:
        report = {'bound':args.bound,'points_sha256':hashlib.sha256(POINTS.read_bytes()).hexdigest(),
                  'rank_three_boxes':sum(row['coefficient_box_positive']>0 for row in families),
                  'twists':families, 'graph':graph.search(new_pivots=True)}
    print(json.dumps(report,indent=2))

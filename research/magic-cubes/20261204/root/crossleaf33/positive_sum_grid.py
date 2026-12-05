"""Join equal positive cube sums from the 56 archived elliptic twists."""
import argparse
import hashlib
import json
from itertools import combinations, product

from rank_grid import HERE, POINTS, extend
from search import INFINITY, NEW_PIVOT, add


def positive_sums(basis, twist, bound):
    tables = []
    for generator in map(tuple,basis):
        table = {0:INFINITY}
        for k in range(1,bound+1):
            a,b,c = add(table[k-1],generator,twist)
            table[k] = a,b,c
            table[-k] = b,a,c
        tables.append(table)
    sums = set()
    for coeff in product(range(-bound,bound+1),repeat=3):
        if next((x for x in coeff if x),0) <= 0:
            continue
        p = INFINITY
        for i,table in zip(coeff,tables):
            p = add(p,table[i],twist)
        a,b,c = p
        assert a**3+b**3 == twist*c**3
        if min(a,b,c)>0:
            sums.add((max(a,b),min(a,b),c))
    return sums


def expand(bound):
    graph,_ = extend(bound)
    # Tag all previously added positive-difference edges as one prior family.
    for row in graph.neighbors:
        for i,mask in row.items():
            if mask == NEW_PIVOT:
                row[i] = 16
    twists = []
    for record in json.loads(POINTS.read_bytes())['twists']:
        twist = record['twist']
        points = {(max(a,b),min(a,b),c) for a,b,c in record['points'] if min(a,b,c)>0}
        bounded = len(points)
        boxed = set()
        if record['rank_three']:
            boxed = positive_sums(record['rank_three']['basis'],twist,bound)
            points.update(boxed)
        quartets = 0
        for (u,v,c),(s,t,d) in combinations(sorted(points),2):
            quartet = (u*d,s*c,t*c,v*d)
            if len(set(quartet)) == 4:
                graph.quartet(*quartet,NEW_PIVOT)
                quartets += 1
        twists.append({'twist':twist,'bounded_positive_sums':bounded,
                       'box_positive_sums':len(boxed),'union':len(points),'quartets':quartets})
    return graph,twists


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--bound',type=int,default=2)
    parser.add_argument('--audit',action='store_true')
    options = parser.parse_args()
    graph,twists = expand(options.bound)
    if options.audit:
        from audit import verify_graph_counts
        before = json.loads((HERE/f'positive-sums-{options.bound}.json').read_bytes())
        report = verify_graph_counts(graph,before['graph'],True)
    else:
        result = graph.search(new_pivots=True)
        result['source_edges'][16] = result['edge_masks'].get(16,0)
        report = {'bound':options.bound, 'points_sha256':hashlib.sha256(POINTS.read_bytes()).hexdigest(),
                  'twists':twists, 'graph':result}
    print(json.dumps(report,indent=2))

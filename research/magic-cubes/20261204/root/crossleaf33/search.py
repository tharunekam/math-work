"""Join CP30/31, CP32 and height-3000 archived cube-quartet graphs exactly."""
import argparse
import csv
import hashlib
import json
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from verify_graph import verify_and_convert

MIXED, LEAF, ARCHIVE, NEW_PIVOT = 1, 2, 4, 8
INFINITY = (1, -1, 0)


def normalize(a, b, c):
    common = math.gcd(a, b, c)
    if c == 0:
        assert a == -b
        return INFINITY
    sign = 1 if c > 0 else -1
    return (sign * a // common, sign * b // common, abs(c) // common)


def add(p, q, twist):
    """Chord/tangent group law on X³+Y³=DZ³, with flex (1:-1:0)."""
    a, b, c = p
    x, y, z = q
    if not c:
        return q
    if not z:
        return p
    if p == q:
        return normalize(-b * (2*a**3+b**3), a * (a**3+2*b**3), c * (a**3-b**3))
    u = a*a*x + b*b*y - twist*c*c*z
    v = a*x*x + b*y*y - twist*c*z*z
    return normalize(u*y-v*b, u*x-v*a, u*z-v*c)


def positive_representations(seeds, twist, bound):
    """One coefficient tuple per simultaneous-sign pair; return positive differences."""
    multiples = []
    for seed in seeds:
        table = {0: INFINITY}
        for k in range(1, bound+1):
            x, y, z = add(table[k-1], seed, twist)
            table[k] = x, y, z
            table[-k] = y, x, z
        multiples.append(table)
    for coeff in product(range(-bound, bound+1), repeat=len(seeds)):
        if next((x for x in coeff if x), 0) <= 0:
            continue
        point = INFINITY
        for k, table in zip(coeff, multiples):
            point = add(point, table[k], twist)
        x, y, z = point
        assert x**3 + y**3 == twist*z**3
        if z and x*y < 0:
            yield max(x, y), -min(x, y), z


def rat(a, b):
    common = math.gcd(a, b)
    return (a//common, b//common)


def cube_root(n):
    if n < 2:
        return n
    high = 1 << ((n.bit_length()+2)//3)
    while True:
        lower = (2*high+n//(high*high))//3
        if lower >= high:
            return high
        high = lower


class Graph:
    def __init__(self):
        self.ids = {}
        self.ratios = []
        self.neighbors = []

    def vertex(self, a, b):
        key = rat(a, b)
        index = self.ids.get(key)
        if index is None:
            index = len(self.ratios)
            self.ids[key] = index
            self.ratios.append(key)
            self.neighbors.append({})
        return index

    def edge(self, pivot, a, b, source):
        i, j = self.vertex(a, pivot), self.vertex(b, pivot)
        if source == NEW_PIVOT and j in self.neighbors[i]:
            return
        mask = self.neighbors[i].get(j, 0) | source
        self.neighbors[i][j] = self.neighbors[j][i] = mask

    def quartet(self, w, x, y, z, source, all_pivots=True):
        assert min(w,x,y,z) > 0 and w**3 + z**3 == x**3 + y**3
        if len({w,x,y,z}) < 4:
            return
        self.edge(w, x, y, source)
        if all_pivots:
            self.edge(z, x, y, source)
            self.edge(x, w, z, source)
            self.edge(y, w, z, source)

    def join_representations(self, points):
        for (u,v,c), (s,t,d) in combinations(sorted(set(points)), 2):
            self.quartet(u*d, v*d, s*c, t*c, MIXED)

    def search(self, new_pivots=False):
        wedge_counts = Counter()
        closures = []
        negative = 0
        # Edges are partitioned by their complete source mask. A wedge with
        # disjoint masks cannot have been tested within any one input graph.
        for center, neighbors in enumerate(self.neighbors):
            groups = defaultdict(list)
            for endpoint, mask in neighbors.items():
                groups[mask].append(endpoint)
            mask_pairs = list(combinations(sorted(groups), 2))
            if new_pivots and NEW_PIVOT in groups:
                mask_pairs.append((NEW_PIVOT, NEW_PIVOT))
            for first, second in mask_pairs:
                if new_pivots:
                    if NEW_PIVOT not in (first, second):
                        continue
                elif first & second:
                    continue
                pairs = (combinations(groups[first], 2) if first == second
                         else product(groups[first], groups[second]))
                for i,j in pairs:
                    wedge_counts[first,second] += 1
                    a,b = self.ratios[i]
                    c,d = self.ratios[j]
                    n = (a*d)**3 + (c*b)**3 - (b*d)**3
                    if n <= 0:
                        negative += 1
                        continue
                    r = cube_root(n)
                    if r**3 == n:
                        closures.append({'vertices':[self.ratios[k] for k in (center,i,j)],
                                         'closure':rat(r,b*d), 'source_masks':[first,second]})

        # Each 4-cycle is assigned to its highest-degree vertex; index breaks ties.
        # At that vertex, two length-two paths with the same endpoint form a cycle.
        ranks = [(len(row),i) for i,row in enumerate(self.neighbors)]
        cycles = 0
        witnesses = []
        for top, row in enumerate(self.neighbors):
            if len(row) < 2:
                continue
            via = {}
            for middle in row:
                if ranks[middle] >= ranks[top]:
                    continue
                for opposite in self.neighbors[middle]:
                    if ranks[opposite] >= ranks[top]:
                        continue
                    if opposite in via:
                        for other in via[opposite]:
                            cycles += 1
                            rows = [Fraction(*self.ratios[k]) for k in (top,opposite)]
                            cols = [Fraction(*self.ratios[k]) for k in (other,middle)]
                            witness = verify_and_convert(rows, cols)
                            if witness is not None:
                                witnesses.append(witness)
                    via.setdefault(opposite, []).append(middle)

        edge_masks = Counter(mask for i,row in enumerate(self.neighbors)
                             for j,mask in row.items() if i < j)
        return {'vertices':len(self.ratios), 'edges':sum(edge_masks.values()),
                'edge_masks':dict(sorted(edge_masks.items())),
                'source_edges':{s:sum(n for m,n in edge_masks.items() if m&s)
                                for s in (MIXED, LEAF, ARCHIVE, NEW_PIVOT) if s < NEW_PIVOT or new_pivots},
                'all_wedges':sum(math.comb(len(row),2) for row in self.neighbors),
                'cross_wedges':sum(wedge_counts.values()),
                'cross_wedges_by_masks':{f'{a}+{b}':n for (a,b),n in sorted(wedge_counts.items())},
                'cross_nonpositive':negative, 'cross_positive_cube_closures':closures,
                'all_four_cycles':cycles, 'verified_distinct_grids':witnesses}


def load(name):
    return json.loads((ROOT / name).read_bytes())


def build(new_pivots=False):
    graph = Graph()
    a = load('crossbasis30/results.json')['representations']
    graph.join_representations([tuple(int(row[k]) for k in ('u','v','c')) for row in a])
    b = load('mixed31/results.json')['Brepresentations']
    graph.join_representations([tuple(map(int,row)) for row in b])

    differences = defaultdict(list)
    for x in range(2,241):
        for y in range(1,x):
            differences[x**3-y**3].append((x,y))
    seed_pairs = set()
    for pairs in differences.values():
        for (u,v), (s,t) in combinations(pairs, 2):
            g = math.gcd(u,v,s,t)
            seed_pairs.add((u//g,v//g,s//g,t//g))
    assert len(seed_pairs) == 174
    for u,v,s,t in sorted(seed_pairs):
        points = positive_representations([(u,-v,1),(s,-t,1)],u**3-v**3,3)
        graph.join_representations(points)

    for a,b in product(range(1,61),repeat=2):
        if a == b or math.gcd(a,b) != 1:
            continue
        for u,v,c in positive_representations([(b,-a,1)],b**3-a**3,12):
            graph.quartet(b*c,a*c,u,v,MIXED)

    leaf_quartets = []
    leaf = load('leaf32/results.json')
    for row in leaf['rank2']:
        a,b = map(int,row['center'].split('/'))
        x,y,z = map(int,row['Q'])
        assert x>0 and y<0 and x**3+y**3 == (b**3-a**3)*z**3
        graph.quartet(b*z,a*z,x,-y,LEAF,False)
        if new_pivots:
            leaf_quartets.append((b*z,a*z,x,-y))
        for u,v,c in positive_representations([(b,-a,1),(x,y,z)],b**3-a**3,leaf['N']):
            graph.quartet(b*c,a*c,u,v,LEAF,False)
            if new_pivots:
                leaf_quartets.append((b*c,a*c,u,v))

    with (ROOT/'edges-3000.tsv').open() as stream:
        for row in csv.DictReader(stream,delimiter='\t'):
            a,b,c,d,e,f = [int(row[k]) for k in 'abcdef']
            pivot = math.lcm(b,d,f)
            graph.quartet(pivot,a*(pivot//b),c*(pivot//d),e*(pivot//f),ARCHIVE)
    for quartet in leaf_quartets:
        graph.quartet(*quartet,NEW_PIVOT)
    return graph


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--complete-leaf-pivots', action='store_true')
    options = parser.parse_args()
    result = build(options.complete_leaf_pivots).search(options.complete_leaf_pivots)
    assert result['source_edges'][MIXED] == 313308
    assert result['source_edges'][LEAF] == 5768
    result['sha256_inputs'] = {
        name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in
        ('crossbasis30/results.json','mixed31/results.json','leaf32/results.json','edges-3000.tsv')
    }
    print(json.dumps(result,indent=2))

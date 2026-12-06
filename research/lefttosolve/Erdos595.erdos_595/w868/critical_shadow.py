"""Find small nonfolding triangle-edge systems in Lalonde's graph6 census.

Usage: python critical_shadow.py [--max-edges 31] crit_11_5.g6 [...]
       python critical_shadow.py --verify-census /path/to/downloads
Counts the input, filters by edge count and four-cliques, and exactly tests
proper 3-colourability of the graph on edges that co-occur in a triangle.
The edge labelling is lexicographic on increasing endpoint pairs.
"""
import argparse
from collections import Counter
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path


def graph6(encoded):
    n = encoded[0] - 63
    if not 0 <= n < 63 or len(encoded) != 1 + (n * (n - 1) // 2 + 5) // 6:
        raise ValueError('expected a small graph6 entry')
    adj = [0] * n
    cursor = 0
    for j in range(n):
        for i in range(j):
            if (encoded[1 + cursor // 6] - 63) & (32 >> (cursor % 6)):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            cursor += 1
    return adj


def triangles(adj):
    return [(i, j, k) for i, j, k in combinations(range(len(adj)), 3)
            if adj[i] & (1 << j) and adj[i] & adj[j] & (1 << k)]


def coloring(neighbors, palette_size, clique):
    def search(colors):
        available = []
        for x, row in enumerate(neighbors):
            if colors[x] < 0:
                forbidden = {colors[y] for y in row if colors[y] >= 0}
                options = [c for c in range(palette_size) if c not in forbidden]
                if not options:
                    return None
                available.append((len(options), -len(row), x, options))
        if not available:
            return colors.copy()
        _, _, x, options = min(available)
        for c in options:
            colors[x] = c
            solution = search(colors)
            if solution is not None:
                return solution
        colors[x] = -1
        return None

    colors = [-1] * len(neighbors)
    for c, x in enumerate(clique):
        colors[x] = c
    return search(colors)


def nonfolding(adj, ts):
    edges = [(i, j) for i, j in combinations(range(len(adj)), 2) if adj[i] & (1 << j)]
    edge_id = {e: i for i, e in enumerate(edges)}
    shadow = [set() for _ in edges]
    labels = []
    for t in ts:
        triple = [edge_id[e] for e in combinations(t, 2)]
        labels.append(triple)
        for x, y in combinations(triple, 2):
            shadow[x].add(y)
            shadow[y].add(x)

    solution = coloring(shadow, 3, labels[0] if labels else [])
    if solution is not None and any(len({solution[i] for i in t}) != 3 for t in labels):
        raise AssertionError('invalid positive 3-colouring certificate')
    return solution is None, edges, labels


def verify_witness(certificate):
    adj = graph6(certificate['graph6'].encode())
    ts = triangles(adj)
    neighbors = [{v for v in range(len(adj)) if row & (1 << v)} for row in adj]
    if coloring(neighbors, 4, ts[0]) is not None:
        raise ValueError('the witness has a four-vertex-colouring')
    pivots = {}
    basis_indices = []
    for i, triple in enumerate(certificate['triangles']):
        row = sum(1 << e for e in triple)
        while row and row.bit_length() - 1 in pivots:
            row ^= pivots[row.bit_length() - 1]
        if row:
            pivots[row.bit_length() - 1] = row
            basis_indices.append(i)
    if basis_indices != list(range(17)) + [18, 20]:
        raise ValueError('wrong triangle cycle-space basis')


def scan(path, max_edges):
    open_file = gzip.open if path.suffix == '.gz' else open
    kept = Counter()
    failing = Counter()
    first = {}
    total = 0
    digest = hashlib.sha256()
    with open_file(path, 'rb') as f:
        for total, line in enumerate(f, 1):
            digest.update(line)
            s = line.rstrip(b'\r\n')
            # All graph6 padding bits are zero. Counting bits before decoding
            # avoids constructing dense matrices for the out-of-budget graphs.
            m = sum(s[1:].translate(BIT_COUNTS))
            if m > max_edges:
                continue
            adj = graph6(s)
            ts = triangles(adj)
            if any(adj[i] & adj[j] & adj[k] for i, j, k in ts):
                continue
            kept[m] += 1
            fails, edges, labels = nonfolding(adj, ts)
            if fails:
                failing[m] += 1
                if m not in first:
                    first[m] = dict(line=total, graph6=s.decode(), edges=edges, triangles=labels)
    return dict(census=path.name, uncompressed_sha256=digest.hexdigest(), records=total,
                k4_free=kept, nonfolding=failing, first_nonfolding=first)


BIT_COUNTS = bytes((x - 63).bit_count() if 63 <= x <= 126 else 0 for x in range(256))
if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--max-edges', type=int, default=31)
    p.add_argument('--verify-census', type=Path, metavar='DIRECTORY')
    p.add_argument('files', nargs='*', type=Path)
    args = p.parse_args()
    if args.verify_census is not None:
        if args.files:
            p.error('choose a census directory or individual files')
        receipt = Path(__file__).with_name('critical-shadow-certificate.json')
        reference = json.loads(receipt.read_text())
        for certified in reference['scans']:
            result = scan(args.verify_census / certified['census'], reference['max_edges'])
            # Convert integer histogram keys and tuple edges to their JSON form.
            if json.loads(json.dumps(result)) != certified:
                raise SystemExit(f"census verification failed for {certified['census']}")
        witness = next(r['first_nonfolding']['29'] for r in reference['scans']
                       if r['census'] == 'crit_11_5.g6')
        verify_witness(witness)
        print(f"Verified {reference['total_records']:,} census records at the 29-edge cutoff.")
    elif args.files:
        print(json.dumps([scan(path, args.max_edges) for path in args.files], indent=2))
    else:
        p.error('provide at least one census file or --verify-census')

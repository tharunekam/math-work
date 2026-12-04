"""Independent exhaustive checker for the explicit star-local obstruction.

Uses only Python's standard library and does not import the search program.
For every vertex it rebuilds all 2^6 possible incident edge sets and checks
every coordinate square directly. No solver verdict is trusted.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
import platform

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / 'star-local-positive-D.json'
raw = INPUT.read_bytes()
obj = json.loads(raw)
n = obj['summary']['n']
assert n == 6
N = 1 << n
listed = [tuple(sorted(e)) for e in obj['edges']]
E = frozenset(listed)
assert len(E) == len(listed) == 124
assert all(0 <= u < v < N and (u ^ v).bit_count() == 1 for u,v in E)

square_vertices = []
square_edges = []
for i,j in combinations(range(n),2):
    for x in range(N):
        if x & ((1<<i)|(1<<j)):
            continue
        a,b,c,d=x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j)
        square_vertices.append((a,b,c,d))
        square_edges.append(frozenset([tuple(sorted(e)) for e in [(a,b),(a,c),(b,d),(c,d)]]))
assert len(square_edges) == 240
assert len(set(square_edges)) == len(square_edges)
assert all(not S <= E for S in square_edges)

sqcounts = Counter()
for S in square_edges:
    retained = S & E
    if len(retained) == 2 and len(set(v for e in retained for v in e)) == 4:
        sqcounts['opposite_two'] += 1
    else:
        sqcounts[str(len(retained))] += 1
assert sqcounts == {'0':6, '1':18, '2':41, '3':170, 'opposite_two':5}
D = sqcounts['0']-sqcounts['opposite_two']
assert D == 1

degrees = [sum(v in e for e in E) for v in range(N)]
assert sum(degrees) == 248
assert Counter(degrees) == {2:2,3:21,4:26,5:13,6:2}
assert sum(d*d for d in degrees) == 1010
assert sum(d*d for d in degrees) == 2*n*len(E)-2*len(square_edges)+2*D

per_vertex = []
legal_total = 0
for v in range(N):
    outside = frozenset(e for e in E if v not in e)
    maximum = -1
    legal = 0
    for mask in range(1<<n):
        incident = frozenset(tuple(sorted((v,v^(1<<i)))) for i in range(n) if (mask>>i)&1)
        candidate = outside | incident
        if any(S <= candidate for S in square_edges):
            continue
        legal += 1
        maximum=max(maximum,len(candidate))
        assert len(candidate) <= len(E), (v,mask,len(candidate))
    assert maximum == 124
    legal_total += legal
    per_vertex.append({'vertex':v,'original_degree':degrees[v],
                       'square_free_reassignments':legal,'max_total_edges':maximum})

receipt = {
    'verified_at_utc':datetime.now(timezone.utc).isoformat(),
    'command':'python3 w33-research/overlap/verify_star_local_counterexample.py',
    'python_version':platform.python_version(),
    'input_file':INPUT.name,'input_sha256':sha256(raw).hexdigest(),
    'verifier_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),
    'n':n,'vertices':N,'edges':len(E),'ambient_edges':n*N//2,
    'density_exact':'31/48','D':D,'square_counts':dict(sqcounts),
    'degree_histogram':dict(Counter(degrees)),
    'all_coordinate_squares_checked':240,
    'star_reassignments_checked':N*(1<<n),
    'square_free_star_reassignments':legal_total,
    'every_star_reassignment_preserves_or_reduces_edge_count':True,
    'globally_extremal_claim':False,
    'full_erdos86_proof_claim':False,
    'per_vertex':per_vertex,
    'exit_status':0,
}
(ROOT/'star-local-verification-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='per_vertex'},indent=2))

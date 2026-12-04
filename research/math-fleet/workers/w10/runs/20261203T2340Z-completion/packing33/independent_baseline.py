"""Independent literal reconstruction of all n=33 packing and Sinz clauses."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

root = Path(__file__).resolve().parent
n, cap = 33, 14
tiles = []
for i in range(n-2):
    for j in range(n-2):
        for a in range(2):
            for b in range(2):
                cells = {(i+2*a,j+k) for k in range(3)} | {(i+k,j+2*b) for k in range(3)}
                assert len(cells) == 5 and all(0 <= r < n and 0 <= c < n for r,c in cells)
                tiles.append(frozenset(cells))
assert len(tiles) == len(set(tiles)) == 3844
incident = {(r,c): [] for r in range(n) for c in range(n)}
for t, cells in enumerate(tiles, 1):
    for cell in cells:
        incident[cell].append(t)
clauses = []
for p, cell in enumerate(incident):
    choices = incident[cell] + [len(tiles)+p+1]
    clauses.append(choices)
    clauses.extend([-x,-y] for x,y in combinations(choices,2))
physical = len(clauses)
start = len(tiles)+n*n
for i in range(n*n):
    hole = len(tiles)+i+1
    row = [start + i*cap + j+1 for j in range(cap)]
    clauses.append([-hole,row[0]])
    if i:
        old = [start + (i-1)*cap+j+1 for j in range(cap)]
        clauses.extend([-old[j],row[j]] for j in range(cap))
        clauses.extend([-hole,-old[j],row[j+1]] for j in range(cap-1))
        clauses.append([-hole,-old[-1]])
variables = start+n*n*cap
text = f'p cnf {variables} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses)
receipt = {'board':n,'hole_cap':cap,'placements':len(tiles),'variables':variables,'physical_clauses':physical,'all_clauses':len(clauses),'cnf_sha256':sha256(text.encode()).hexdigest(),'generator_sha256':sha256(Path(__file__).read_bytes()).hexdigest(),'scope':'Unrestricted board, all four orientations, no assumed corner, symmetry, or fixed-hole constraints'}
(root/'independent-baseline.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))

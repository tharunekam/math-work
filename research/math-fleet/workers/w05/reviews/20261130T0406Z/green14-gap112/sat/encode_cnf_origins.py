"""Reconstruct the retained SAT clauses from signed AP origins and cut82."""

import hashlib
import json
from pathlib import Path

folder = Path(__file__).resolve().parent
grind = folder.parent / 'green112-grind'
state = json.loads((folder / 'cut82-literal-state.json').read_text())
candidates, _, _, doubled, _, _ = [int(x,16) for x in state['fields_hex']]
clauses = {}
for group in range(123):
    negative = group < 108
    size = 3 if negative else 15
    step = group+1 if negative else group-107
    for start in range(218 - (size-1)*step):
        pts = [start + j*step for j in range(size)]
        if negative:
            residual = tuple(-(p+1) for p in pts if not ((doubled >> (9*(2*p))) & 1))
        else:
            residual = tuple(p+1 for p in pts if (candidates >> (9*p)) & 1)
        clauses.setdefault(residual,218*group+start)

def digest(data):
    return hashlib.sha256(data).hexdigest()

records = []
for name, path in [('canonical',grind/'cut82.cnf'),('core',grind/'lrat/core.cnf')]:
    raw = path.read_bytes()
    head, *lines = raw.decode().splitlines()
    count = int(head.split()[3])
    input_rows = [tuple(map(int,line.split())) for line in lines]
    assert len(input_rows) == count and all(x[-1] == 0 for x in input_rows)
    ids = [clauses[x[:-1]] for x in input_rows]
    reconstructed = []
    for origin in ids:
        group, start = divmod(origin,218)
        if group < 108:
            pts = [start+j*(group+1) for j in range(3)]
            row = [-(p+1) for p in pts if not doubled & (1 << (18*p))]
        else:
            pts = [start+j*(group-107) for j in range(15)]
            row = [p+1 for p in pts if candidates & (1 << (9*p))]
        reconstructed.append(' '.join(map(str,row+[0])))
    assert raw == ('\n'.join([head,*reconstructed])+'\n').encode()
    serial = b''.join(i.to_bytes(2,'little') for i in ids)
    path_ids = folder/f'cut82-{name}-origins.le16'
    path_ids.write_bytes(serial)
    records.append({'case':name,'rows':count,'dimacs_sha256':digest(raw),
                    'origin_encoding':'rectangular group*218+start, little-endian uint16',
                    'origin_bytes':len(serial),'origin_sha256':digest(serial),
                    'identical_DIMACS_bytes':True})
(folder/'CUT82-STD-ORIGINS.json').write_text(json.dumps(records,indent=2)+'\n')
print(records)

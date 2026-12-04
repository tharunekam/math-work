"""Intersect the independently necessary local rows and the outer transfer rows."""
import ast
import json
from pathlib import Path
p=Path(__file__).resolve().parent
out=[]
for tw in (1,2):
    basis={};counts={}
    for s in ('replay.txt','real.txt','outer_transfer.txt'):
        for line in (p/s).read_text().splitlines():
            if not line.startswith(('RESTRICTION ','REAL CONSTRAINT ','OUTERROW ')):continue
            row=ast.literal_eval(line[line.index('['):])
            if not line.startswith('OUTERROW ') and row[0]!=tw:continue
            x=row[-1]
            while x and (k:=x.bit_length()-1) in basis:x^=basis[k]
            if x:basis[x.bit_length()-1]=x
        counts[s]=24-len(basis)
    masks=[]
    for free in range(24):
        if free in basis:continue
        v=1<<free
        for k,row in sorted(basis.items()):
            if (row&v).bit_count()%2:v^=1<<k
        assert all((v&r).bit_count()%2==0 for r in basis.values());masks.append(v)
    out.append(dict(twist=[4,7][tw-1],dimension_after=counts,basis=masks))
(p/'combined.json').write_text(json.dumps(out,indent=2)+'\n')
(p/'combined.gp').write_text('outermasks='+str([r['basis'] for r in out])+';\n')
print(out)

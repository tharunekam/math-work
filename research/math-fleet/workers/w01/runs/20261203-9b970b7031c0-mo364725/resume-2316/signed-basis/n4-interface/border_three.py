"""All nonsparse one-row, one-column borders of the unique primitive order-eight 3-minor."""
import hashlib,json
from collections import Counter
from itertools import combinations
from pathlib import Path
import simplex_minors_prerequisite as sm
from extend_eight import bits

here=Path(__file__).parent
p=here/'order-eight-receipt.json'
data=json.loads(p.read_text())
assert data['det_histogram']['3']==1
rows,cols,_=data['witnesses']['3']
pad=1<<max(cols).bit_length()
rows=[s|pad for s in rows];cols=[s|pad for s in cols]
last_rows=sorted({c^v for c in cols for v in bits(c)}-set(rows))
values=Counter(); wits={}
for s in last_rows:
    rs=rows+[s]
    possible={a|b for a,b in combinations(rs,2) if (a^b).bit_count()==2}-set(cols)
    for t in sorted(possible):
        cs=cols+[t]
        a=[[sm.incidence(r,c) for c in cs] for r in rs]
        if any(sum(bool(v) for v in row)<2 for row in a):continue
        det=sm.abs_determinant(a)
        values[det]+=1;wits.setdefault(det,[s,t])
res={'padded_root_rows':rows,'padded_root_columns':cols,'last_rows':len(last_rows),'nonsparse_borders':sum(values.values()),'histogram':dict(values),'representative_added_row_column':wits,'prerequisite_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'code_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
(here/'order-nine-border-receipt.json').write_text(json.dumps(res,indent=2)+'\n')
print(res['nonsparse_borders'],res['histogram'])

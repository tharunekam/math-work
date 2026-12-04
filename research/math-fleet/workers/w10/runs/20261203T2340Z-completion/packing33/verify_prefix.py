"""Replay every RUP hint from the baseline and check all added input clauses."""
from hashlib import sha256
from pathlib import Path
import json
root=Path(__file__).resolve().parent
def rows(file):
    with file.open() as f:
        for line in f:
            if line.startswith(('c','p')): continue
            yield list(map(int,line.split()))
base=root/'baseline.cnf'; extended=root/'strengthened.cnf'; prefix=root/'geometry-prefix.lrat'
mapping={int(k):v for k,v in json.loads((root/'cut-id-map.json').read_text()).items()}
assert sha256(base.read_bytes()).hexdigest()==json.loads((root/'independent-baseline.json').read_text())['cnf_sha256']
database=[None]
for row in rows(base):
    assert row[-1]==0
    database.append(row[:-1])
m=len(database)-1
for line in rows(prefix):
    idx=line[0]; assert idx==len(database)
    sep=line.index(0); clause=line[1:sep]; hints=line[sep+1:-1]
    assert line[-1]==0 and hints
    values={abs(x):x<0 for x in clause}
    assert len(values)==len(clause)
    for k,h in enumerate(hints):
        assert 0<h<idx
        unresolved=[]
        for v in database[h]:
            val=values.get(abs(v))
            if val is None: unresolved.append(v)
            else: assert val!=(v>0), (idx,h,'already satisfied')
        if unresolved:
            assert len(unresolved)==1 and k<len(hints)-1,(idx,h,'not unit or missing conflict',unresolved)
            u=unresolved[0];values[abs(u)]=u>0
        else: assert k==len(hints)-1,(idx,'early conflict')
    database.append(clause)
for i,row in enumerate(rows(extended),1):
    src=i if i<=m else mapping[i]
    assert database[src]==row[:-1] and row[-1]==0
assert i==m+len(mapping)
dig=lambda p:sha256(p.read_bytes()).hexdigest()
result=dict(baseline_sha256=dig(base),extended_sha256=dig(extended),prefix_sha256=dig(prefix),checker_sha256=dig(Path(__file__)),baseline_clauses=m,derived_steps=len(database)-m-1,additional_clauses=len(mapping),status='all added clauses verified RUP consequences of the unrestricted baseline',empty_clause_reached=any(c==[] for c in database[1:]))
(root/'prefix-replay.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)

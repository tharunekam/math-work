"""Read the native C90 text back into physical arcs and check its archived hash."""
from hashlib import sha256
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
model=json.loads((HERE/'controls/C90.model.json').read_bytes())
problem=(HERE/'controls/C90.dlx').read_bytes()
assert sha256(problem).hexdigest()==model['problem_sha256']
lines=iter(problem.splitlines())
ncols,nc,nrows=map(int,next(lines).split())
n=model['free_slots']
assert (ncols,nc,nrows)==(2*n+1,model['chain_components'],model['rows'])
rows=[]
for line in lines:
    ncov,ne,*payload=map(int,line.split())
    cols,arcs=payload[:ncov],payload[ncov:]
    assert ncov in (2*ne,2*ne+1) and len(arcs)==2*ne and len(set(cols))==ncov
    tail_ids,head_ids=cols[:ne],[c-n for c in cols[ne:2*ne]]
    assert all(0<=i<n for i in tail_ids+head_ids)
    row=[]
    for j,(tail,head) in enumerate(zip(tail_ids,head_ids)):
        assert arcs[2*j:2*j+2]==[model['tail_components'][tail],model['head_components'][head]]
        row.append([model['tail_labels'][tail],model['head_labels'][head]])
    pole=sum(row[0])
    assert all(sum(edge)==pole for edge in row)
    assert cols[2*ne:]==([2*n] if pole%2 else [])
    rows.append([pole,row])
expected='51e14720c4e1f7834ec583b76775d96451ae94001e760f16f1229ed0393a0476'
assert len(rows)==nrows and sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()==expected
print(json.dumps({'reconstructed_rows':nrows,'row_catalog_sha256':expected,'matching_canonical_order':True,
                  'all_native_components_and_column_semantics_confirmed':True},sort_keys=True))

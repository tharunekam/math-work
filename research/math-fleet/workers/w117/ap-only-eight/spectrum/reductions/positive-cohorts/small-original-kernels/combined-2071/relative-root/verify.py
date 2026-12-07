"""Check the small conditional root, its 237 independent deletion models, and its origin indices."""
import json
from pathlib import Path
p=Path(__file__).resolve().parent
q=json.loads((p/'source-map.json').read_text());rows=q['original_rows']+q['relative_hypotheses'];db=list(rows)
for a in q['steps']:
    assert a['id']==1+len(db)
    facts={-x for x in a['clause']}
    for i,h in enumerate(a['hints']):
        r=db[h-1];assert not any(x in facts for x in r)
        left=[x for x in r if -x not in facts]
        if i+1==len(a['hints']):assert not left
        else:
            assert len(left)==1;facts.add(left[0])
    db.append(a['clause'])
assert db[-1]==[]
ws=json.loads((p/'deletions.json').read_text());assert len(ws)==len(rows)==237
for j,w in enumerate(ws):
    assert w['omit']==j+1;red=set(w['model_red']);assert all(1<=x<=278 for x in red)
    assert [k for k,r in enumerate(rows) if not any((abs(x) in red)==(x>0) for x in r)]==[j]
print('checked',len(rows),'input clauses,',len(q['steps']),'positive steps,',len(ws),'single-deletion models')

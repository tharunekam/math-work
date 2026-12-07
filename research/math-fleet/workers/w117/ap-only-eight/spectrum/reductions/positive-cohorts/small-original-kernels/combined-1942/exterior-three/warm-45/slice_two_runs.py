"""Extract short consequences across two positive-LRAT runs on the same residual."""
from pathlib import Path
import json,hashlib
def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def backwards(f,block=1<<20):
    end=f.seek(0,2); suffix=b''
    while end:
        beg=max(0,end-block);f.seek(beg);chunks=(f.read(end-beg)+suffix).split(b'\n')
        yield from reversed(chunks[1:]);suffix=chunks[0];end=beg
    if suffix:yield suffix
def closure(path,base,goals):
    ids=set(goals);used=set();inputs=set()
    with path.open('rb') as f:
        for b in backwards(f):
            prefix=b.split(b' ',2)
            if len(prefix)<3 or prefix[1]==b'd':continue
            key=int(prefix[0])
            if key not in ids:continue
            w=list(map(int,b.split()));n=w.index(0);hs=w[n+1:-1]
            assert w[-1]==0 and hs and all(0<h<key for h in hs)
            ids.remove(key);used.add(key)
            for h in hs:
                if h>base: ids.add(h)
                else: inputs.add(h)
    assert not ids,sorted(ids)[:20]
    return used,inputs
def scan(f,allowed):
    for b in f:
        ss=b.split(b' ',2)
        if len(ss)<3 or ss[1]==b'd' or int(ss[0]) not in allowed:continue
        w=list(map(int,b.split()));n=w.index(0);yield w[0],w[1:n],w[n+1:-1]
root=Path('/home/agent/w117-ext3-2188');out=root/'learning-lineage';out.mkdir(exist_ok=True)
p0=root/'2188.lrat';p1=root/'warm.lrat';m0=json.load((root/'restart.json').open());m1=json.load((root/'restart-next.json').open())
assert sha(p0)==m0['earlier_lrat_sha256'] and sha(p1)==m1['earlier_lrat_sha256']
assert m1['input_sha256']==m0['resumed_input_sha256'] and not m0['assigned_source_bcp'] and not m1['assigned_source_bcp']
def cnf(p):return [list(map(int,s.split()[:-1])) for s in p.read_text().splitlines()[1:]]
origin=m0['input_rows'];b1=m1['input_rows'];basis=cnf(root/'warm.cnf');new=cnf(root/'warm-next.cnf')
assert len(basis)==b1 and new[:b1]==basis and new[:origin]==cnf(root/'2188.cnf')
ids=m1['selected_prior_lrat_ids'];short={i:c for i,c in zip(ids,new[b1:]) if len(c)==5};assert len(short)==45
used1,prem=closure(p1,b1,short);oldIds=m0['selected_prior_lrat_ids'];relative={i:oldIds[i-origin-1] for i in prem if i>origin}
used0,oldPrem=closure(p0,origin,relative.values());assert len(relative)==len(set(relative.values()))
idx=origin;tr0={};tr1={};rows={}
dest=out/'two-stage-45.lrat'
with dest.open('w') as f:
    def emit(c,h):
        global idx
        idx+=1;f.write(f'{idx} '+' '.join(map(str,c))+' 0 '+' '.join(map(str,h))+' 0\n');return idx
    inv={v:k for k,v in relative.items()}
    with p0.open('rb') as q:
        for j,c,h in scan(q,used0):
            tr0[j]=emit(c,[x if x<=origin else tr0[x] for x in h])
            if j in inv:assert set(c)==set(basis[inv[j]-1])
    with p1.open('rb') as q:
        for j,c,h in scan(q,used1):
            tr1[j]=emit(c,[x if x<=origin else tr0[relative[x]] if x<=b1 else tr1[x] for x in h])
            if j in short:
                assert set(c)==set(short[j]);rows[j]={'doubly_lifted_id':tr1[j],'residual_literals':c}
assert len(rows)==45
r={'base_rows':origin,'warm_rows':b1,'projected_saved_targets':list(rows.values()),'earlier_required_seed_records':len(relative),'first_proof_additions':len(used0),'second_proof_additions':len(used1),'positive_only_merged_additions':idx-origin,'first_lrat_sha256':sha(p0),'second_lrat_sha256':sha(p1),'combined_lrat_sha256':sha(dest),'bytes':dest.stat().st_size}
(out/'projected-inputs.json').write_text(json.dumps(r,indent=2)+'\n')
print('Merged original projected branches:',{k:v for k,v in r.items() if k!='projected_saved_targets'},flush=True)

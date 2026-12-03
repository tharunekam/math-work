"""Rebuild every finite flow and validate exact capacities and conservation."""
import contextlib
import hashlib
import io
import json
from pathlib import Path

import anchor_flow
import residual_flow
from transport import Dinic

B=Path(__file__).resolve().parent
files=[Path(__file__), B/'anchor_flow.py',B/'residual_flow.py',B.parent/'structural'/'transport.py',B.parent/'structural'/'minshift.py']
source_hash={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
base_flow=Dinic.flow
receipts=[]

def checked_flow(net,src,sink,limit):
    edges=[(u,i,cap) for u,adj in enumerate(net.g) for i,(v,cap,rev) in enumerate(adj) if cap]
    val=base_flow(net,src,sink,limit)
    bal=[0]*len(net.g);digest=hashlib.sha256()
    for u,i,cap in edges:
        v,left,rev=net.g[u][i]
        used=cap-left
        assert len(net.g[v])>rev and net.g[v][rev]==[u,used,i]
        assert 0<=used<=cap
        bal[u]-=used;bal[v]+=used
        if used:digest.update(f'{u}:{i}:{v}:{used}/{cap}\n'.encode())
    assert bal[src]==-val and bal[sink]==val
    assert all(x==0 for i,x in enumerate(bal) if i not in (src,sink))
    receipts.append(dict(nodes=len(net.g),edges=len(edges),delivered=val,demand=limit,
                         flow_sha256=digest.hexdigest()))
    return val

Dinic.flow=checked_flow
print(json.dumps(dict(source_sha256=source_hash,method='exact integer flows, every capacity and all vertex balances tested')),flush=True)
for n in range(7,17):
    D=2*n*(n-1);receipts.clear()
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):anchor_flow.audit(n)
    anchor=json.loads(buf.getvalue());good=set(anchor['passing'])
    assert len(receipts)==D+1
    degree_proofs={}
    for d,row in enumerate(receipts):
        assert (row['delivered']==row['demand'])==(d in good)
        if d in good:degree_proofs[d]=dict(kind='common_anchor',**row)
    receipts.clear();coef=residual_flow.calc(n)
    for d in range(D+1):
        if d in good:continue
        before=len(receipts);row=residual_flow.layer(n,D-d,coef)
        assert row['passed'] and row['deficit']==0
        if len(receipts)>before:
            f=receipts[-1];assert f['delivered']==f['demand']
            degree_proofs[d]=dict(kind='translated_muirhead',**f)
        else:degree_proofs[d]=dict(kind='nonnegative_orbit_coefficients',shapes=row['shapes'])
    assert set(degree_proofs)==set(range(D+1))
    print(json.dumps(dict(n=n,degrees=D+1,anchor=len(good),residual=D+1-len(good),by_degree=degree_proofs)),flush=True)

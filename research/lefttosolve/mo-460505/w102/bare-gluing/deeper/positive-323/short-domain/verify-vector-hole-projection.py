"""Prove the archived conditional signed-hole table is exactly the previously checked local model set."""
from argparse import ArgumentParser
from base64 import b64decode
from hashlib import file_digest, sha256
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
import json
from pathlib import Path
from zlib import decompress
import numpy as np

H=Path(__file__).resolve().parent;V=2187;d=1297
def read(name):return json.loads((H/name).read_bytes())
def sha(b):return sha256(b).hexdigest()
def module(n):
    spec=spec_from_file_location(n,H/(n+'.py'));m=module_from_spec(spec);spec.loader.exec_module(m);return m
def main():
    p=ArgumentParser(description=__doc__);p.add_argument('old_mask',type=Path);p.add_argument('incidence_classes',type=Path);p.add_argument('hole_table',type=Path)
    a=p.parse_args();audit=module('audit-vector-1297');A,neg,rep=audit.field_tables()
    pri=a.old_mask.read_bytes();assert sha(pri)=='41d834005d66466e7da9747b7486c3fb0ba11c79da158b101aa3155c423ce25c'
    mask=np.unpackbits(np.frombuffer(pri,np.uint8),bitorder='little')[:V*V].reshape(V,V)
    with a.incidence_classes.open('rb') as label_source:
        assert file_digest(label_source,'sha256').hexdigest()=='af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc'
    groups=np.memmap(a.incidence_classes,dtype='<u4',mode='r',shape=(3481,V))
    book=json.loads(a.hole_table.read_bytes());raw=decompress(b64decode(book['data']))
    assert sha(raw)==book['sha256'] and len(raw)==V*V
    P=np.frombuffer(raw,np.uint8).reshape(V,V);assert np.all(P<64)
    target=read('vector-1297-census.json');catalogue=read('direct-census.json')['sample_record']
    D=module('verify-physical-translated').reconstruct(catalogue)
    ns=set(read('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
    ns.update(np.flatnonzero(mask[:,0]));native=set()
    def support(x,y):return tuple(sorted((int(rep[x]),int(rep[y]),int(rep[A[x,y]]),int(rep[A[x,neg[y]]]))))
    for v,t in D.items():
        if t:ns.update([int(rep[v]),int(rep[t])]);native.add(support(v,t))
    blob=decompress(b64decode(read('nonvector-fragments.json')['data']));assert sha(blob)=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad'
    pairrows={};known=np.zeros((3481,(V+7)//8),dtype=np.uint8)
    for f,(_,points,_) in enumerate(json.loads(blob)):
        for p0 in points:known[f,p0//8]|=1<<(p0%8)
        for x,y in combinations(points,2):
            e=int(rep[A[x,neg[y]]]);pairrows.setdefault(e,[]).append([f,x,y,int(A[x,y])])
    pairs={e:np.array(vals,dtype='i4').T for e,vals in pairrows.items()}
    dirs,all_tables=audit.templates()
    idx=np.full(27,-1,dtype=int);idx[dirs]=np.arange(13);idx[neg[dirs]]=np.arange(13)
    tables=all_tables[all_tables[:,0]!=0];row_id=np.arange(len(tables))
    t0=tables[:,0];u0=tables[row_id,idx[t0]];v0=tables[row_id,idx[u0]]
    assert np.all(u0>0) and np.all(v0>0) and np.array_equal(tables[row_id,idx[v0]],t0)
    keys=sorted(support(u,v) for u,v in audit.quotient_planes())
    ranges={keys[i]:finish for i,_,finish in target['before_and_after_by_basis'] if finish}
    assert len(ranges)==1698
    options=np.array([int(i).bit_count() for i in range(64)],dtype=np.uint8)
    per_t=np.zeros(V,dtype='i8')
    for q,expected in ranges.items():
        u,v=q[:2];h=[d,int(A[u,v]),int(A[u,neg[v]])]
        pts=np.zeros(27,dtype=np.int16)
        for i,b in enumerate(h):pts=A[pts,np.choose((np.arange(27)//(3**i))%3,[0,b,neg[b]])]
        assert len(set(pts))==27
        t,s,c=pts[t0],pts[u0],pts[v0]
        arms=np.sort(np.column_stack((np.full_like(t,d),rep[A[d,t]],rep[A[neg[d],t]])),axis=1)
        slot=np.argmax(arms==rep[c,None],axis=1)
        assert np.all(arms[row_id,slot]==rep[c])
        col=2*slot+(c!=rep[c])
        yes=(P[t,s] & (1<<col))!=0
        selected=tables[yes];assert len(selected)==expected
        per_t += np.bincount(t[yes],minlength=V)
        axes=rep[pts[dirs]];aset=set(axes)
        assert all(not (aset&set(w)) or set(w)<=aset for w in native)
        for j,e in enumerate(axes):
            totals=pts[selected[:,j]]
            assert not np.any(mask[e,totals]) and (e not in ns or np.all(totals!=0))
            assert e not in D or np.all(totals==D[e])
        clauses=[];required=set()
        for j,e in enumerate(axes):
            if e not in pairs:continue
            f,x,y,tot=pairs[e];z=A[neg[tot,None],pts];legal=(z!=x[:,None])&(z!=y[:,None])
            cs=np.arange(27,dtype='<u4')[None,:]+27*j
            rows=groups[f[:,None],z]*np.uint32(512)+cs
            clauses.append(rows[legal]);required.update((j,int(k)) for k in np.flatnonzero((legal & ((known[f[:,None],z//8]>>(z%8))&1).astype(bool)).any(axis=0)))
        for j,k in required:assert np.all(selected[:,j]==k)
        x=np.unique(np.concatenate(clauses));same=(x[1:]//512==x[:-1]//512)
        for left,right in np.unique(np.stack((x[1:][same]%512,x[:-1][same]%512),axis=1),axis=0):
            assert np.all((selected[:,left//27]==left%27)==(selected[:,right//27]==right%27))
    # Each positive (t,u) fixes H=span(d,t,u), so these individually feasible
    # models cannot be reused on any other vector space. Equality with the prior
    # independent branching census establishes that the list is exhaustive.
    counts=np.array([options[row].sum() for row in P])
    assert np.array_equal(per_t,counts) and per_t.tolist()==target['after_count_by_sum']
    assert int(counts.sum())==977448 and np.count_nonzero(P)==265348 and np.count_nonzero(counts)==879
    forced=[[t,int(np.flatnonzero(row)[0])] for t,row in enumerate(P) if np.count_nonzero(row)==1]
    assert forced==book['compulsory_signed_successors']
    print(json.dumps({'local_models':int(counts.sum()),'feasible_ordered_signed_pairs':int(np.count_nonzero(P)),'uniquely_determined_successors':len(forced),'sha256':sha(raw)}))
if __name__=='__main__':main()

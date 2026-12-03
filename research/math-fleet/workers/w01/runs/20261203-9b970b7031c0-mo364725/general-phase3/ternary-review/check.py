"""Independent modular enumeration with rigorous determinant bounds and CRT."""
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import combinations,islice
from math import comb,prod
from pathlib import Path
import json
import numpy as np

here=Path(__file__).resolve().parent
phase=next(p for p in here.parents if p.name=='general-phase3')
src=phase/'multiprime/checkpoint-ternary-f74b142f6da4'
sample=json.loads((src/'ternary-examples.json').read_text())
manifest=json.loads((src/'manifest.json').read_text())
assert all(sha256((src/k).read_bytes()).hexdigest()==v for k,v in manifest['hashes'].items())

def chart(m):
    graph=list(combinations(range(1,m),2))
    pos={e:i for i,e in enumerate(graph)};tria=list(combinations(range(m),3))
    matrix=np.zeros((len(tria),len(graph)),dtype=np.int64)
    for i,(a,b,c) in enumerate(tria):
        matrix[i,pos[b,c]]=1
        if a:matrix[i,pos[a,c]]=-1;matrix[i,pos[a,b]]=1
    return matrix,tria

def detmany(mats,p):
    m=mats%p;n=len(m[0]);batch=np.arange(len(m))
    vals=np.ones(len(m),dtype=np.int64); inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)])
    for i in range(n):
        piv=i+np.argmax(m[:,i:,i]!=0,axis=1)
        x=m[batch,piv,i].copy()
        vals=vals*x*np.where(piv!=i,-1,1)%p
        temp=m[:,i,:].copy();m[:,i,:]=m[batch,piv,:];m[batch,piv,:]=temp
        if i+1<n:
            coef=m[:,i+1:,i]*inv[x,None]%p
            m[:,i+1:,i+1:]=(m[:,i+1:,i+1:]-coef[:,:,None]*m[:,None,i,i+1:])%p
    return vals

M,tri=chart(6)
trials=combinations(range(len(tri)),10);counts=Counter()
# Hadamard bound sqrt(3)^10=243<509/2.
while chunk:=list(islice(trials,1536)):
    residues=detmany(M[np.array(chunk)],509)
    counts.update(np.minimum(residues,509-residues).tolist())
assert {str(k):v for k,v in counts.items()}==sample['six']['absolute_determinant_histogram']

M,tri=chart(13);data=sample['thirteen'];d={t:i for i,t in enumerate(tri)}
fixed=[d[tuple(t)] for t in data['contracted']]
five=[d[tuple(t)] for t in data['five_triangles']]
mats=M[np.array([fixed+list(x) for x in combinations(five,2)])]
ps=[1009,1013,1019,1021,1031,1033];Q=prod(ps); bound=3**33
assert Q>2*bound
rv=[detmany(mats,p) for p in ps]
dets=[]
for residues in zip(*rv):
    x=sum(int(r)*(Q//p)*pow(Q//p,-1,p) for p,r in zip(ps,residues))%Q
    dets.append(x-Q if x>Q//2 else x)
assert dets==[-1,1,-1,1,-2,1,-3,1,1,-2]
print(json.dumps({'six_vertices':{'independent_method':'batched modular Gaussian determinants with modulus above twice Hadamard bound','candidate_count':sum(counts.values()),'histogram':dict(sorted(counts.items()))},'thirteen_vertices':{'method':'six independent prime-field Gaussian determinants, recovered signed integer by CRT and Hadamard','contracted_set_size':len(fixed),'rank_two_points':len(five),'max_abs_det_bound':bound,'crt_modulus':Q,'signed_pair_determinants':dets}},indent=2))

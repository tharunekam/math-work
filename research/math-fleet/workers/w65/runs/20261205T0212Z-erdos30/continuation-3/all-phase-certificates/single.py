"""Directly enumerate every cut on the sole phase scoring below eight at q=512."""
from pathlib import Path
from collections import defaultdict
import json
import numpy as np

def run(q,a,limit):
    V=q*q-1
    poly={128:0x402b,512:0x40027}[q]
    powers=np.empty(V,np.int32);t=1
    for i in range(V):
        powers[i]=t;t <<= 1
        if t&q**2:t^=poly
    assert t==1 and np.unique(powers).size==V
    inds=np.arange(V,dtype=np.int64)
    D=inds[(powers^powers[inds*q%V])==1]
    E=a+np.sort((5*D)%V);E%=V
    labels=list(map(int,np.concatenate((D,E))))
    indices=defaultdict(list)
    for i,y in enumerate(labels):indices[y].append(i)
    # Count using the full typed population directly. A nonzero r has
    # exactly 8 oriented pairs iff it is saturated and outside the subgroup.
    multiplicity=np.zeros(V,np.int16)
    v=np.array(labels,dtype=np.int64)
    for y in labels:np.add.at(multiplicity,(v-y)%V,1)
    rs=np.flatnonzero(multiplicity[:V//16+1]==8)
    rs=rs[(rs>0)&(rs%(q+1)!=0)][:limit]
    assert len(rs)==limit
    active=np.zeros(V,np.uint16)
    occ=np.zeros(len(labels),np.int16)
    checkpoints={}
    for j,r0 in enumerate(rs):
        r=int(r0);edges=[(i,h) for i,y in enumerate(labels) for h in indices.get((y+r)%V,())]
        assert len(edges)==8
        for id in {id for x in edges for id in x}:occ[id]+=1
        charged=np.ones(V,np.bool_)
        for i,h in edges:
            y=labels[i]
            left=(-y-r)%V
            if left+r<=V:charged[left:left+r]=False
            else:charged[left:]=False;charged[:left+r-V]=False
        active+=charged
        if j+1 in {64,96,128,192} or j+1==limit:
            minimum=int(active.min())
            n=int(np.searchsorted(np.sort(occ)[::-1].cumsum(),minimum))+1
            checkpoints[str(j+1)]=dict(min_charged=minimum,loss=n,max_r=r,example_cut=int(np.argmin(active)))
    return dict(q=q,a=a,individual_cuts=V,prefixes=checkpoints)

if __name__=='__main__':print(json.dumps(run(512,90423,192),indent=2))

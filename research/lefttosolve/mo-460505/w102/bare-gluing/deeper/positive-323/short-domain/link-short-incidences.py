"""Link short-direction variables to the affine third-point incidences of nonvector fragment planes."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import hashlib,json
import numpy as np
N=2187
def main():
    pa=ArgumentParser(description=__doc__);pa.add_argument('work',type=Path);pa.add_argument('--model',choices=('bare','1996'),required=True);pa.add_argument('--output',type=Path,required=True);a=pa.parse_args();w=a.work
    ar=np.arange(N,dtype=np.int16);addition=(ar[:,None]*0+ar[None,:]*0).astype(np.int16)
    for k in [1,3,9,27,81,243,729]:addition+=k*((ar[:,None]//k+ar[None,:]//k)%3)
    opp=addition[ar,ar];rep=np.minimum(ar,opp)
    model=a.model=='1996'
    K=np.memmap(w/('conditional-groups.bin' if model else 'labels.bin'),mode='r',dtype='<u4')
    flags=np.fromfile(w/('model-1996-feedback-flags.bin' if model else 'flags.bin'),dtype='u1')
    if not model:phys=flags[K]
    else:phys=flags
    state=np.zeros(len(K),dtype='u1'); ids=np.flatnonzero(phys);state[K[ids]]=phys[ids]; del ids
    D=np.fromfile(w/'geometry.bin',dtype='<i2',count=N);ns=np.fromfile(w/'geometry.bin',dtype='u1',count=N,offset=2*N)
    if model:
        for d,s in [(16,377),(354,377),(361,377),(377,1996),(922,0),(929,0),(942,1996),(1033,23),(1040,23),(1044,23),(1297,1996),(1313,0),(1317,0)]:D[d]=D[opp[d]]=s
    baseline=bytearray((w/'absolute-623267.bin').read_bytes());other=(w/'model-1996-feedback-all.bin').read_bytes() if model else bytearray(len(baseline))
    for d in range(1,N):
        i=N*d
        if ((baseline[i//8]|other[i//8])>>(i%8))&1:ns[d]=1
        if D[d]>0:ns[rep[d]]=ns[rep[D[d]]]=1
    parent={};known={};basis={};facts=[];observed=set()
    def root(c):
        while c in parent:
            u=parent[c]
            if u in parent:parent[c]=parent[u]
            c=u
        return c
    def original(c):
        if c>=0:return int(state[c])
        d=-1-c
        if D[d]==0:return 1
        if ns[d]:return 2
        return 0
    def param(c):return known.get(c,original(c))
    total=len(K)//N
    for f in range(total):
        if f==2:continue
        X=np.flatnonzero(phys[N*f:N*f+N]==1).tolist()
        for x,y in combinations(X,2):
            d=int(rep[addition[y,opp[x]]]);z=int(opp[addition[x,y]]);c=int(K[N*f+z]);q=-1-d
            j=root(q);l=root(c);observed.add(c)
            if j==l:continue
            event=[f,x,y,z,d,c];facts.append(event)
            left=param(j);right=param(l)
            if left|right==3:
                a.output.write_text(json.dumps({'model':a.model,'refuted':True,'edges':facts,'inconsistent':[j,l,basis.get(j,j),basis.get(l,l)]}));print('contradiction reached',event);return
            r=min(j,l);other_root=max(j,l);parent[other_root]=r
            known[r]=left|right
            if left or right:basis[r]=basis.get(j,j) if left else basis.get(l,l)
    newly_false=sorted(c for c in observed if not state[c] and param(root(c))==2)
    newly_true=sorted(c for c in observed if not state[c] and param(root(c))==1)
    new_short=sorted(d for d in range(1,N) if d==rep[d] and not original(-1-d) and param(root(-1-d))==1)
    new_nonshort=sorted(d for d in range(1,N) if d==rep[d] and not original(-1-d) and param(root(-1-d))==2)
    add_false=np.flatnonzero(np.isin(K,newly_false));add_true=np.flatnonzero(np.isin(K,newly_true))
    stat={'model':a.model,'additional_equivalences':len(facts),'known_classes_linked':len(observed),'newly_exterior_classes':len(newly_false),'newly_positive_classes':len(newly_true),'new_exteriors':len(add_false),'new_positives':len(add_true),'new_short':new_short,'new_nonshort':new_nonshort}
    print(json.dumps(stat),flush=True)
    a.output.write_text(json.dumps({**stat,'edges':facts,'newly_exterior_class_ids':newly_false,'newly_positive_class_ids':newly_true},separators=(',',':'))+'\n')
if __name__=='__main__':main()

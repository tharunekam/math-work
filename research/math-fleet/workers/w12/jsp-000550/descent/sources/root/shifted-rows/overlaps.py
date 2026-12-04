"""Exhaustive over all positive starts. Standard library only."""
from math import lcm, prod
from collections import Counter
from hashlib import sha256
import json,sys
def divisors(cut):
    L=lcm(*range(1,cut+1)); left=L; out=[1]
    for p in range(2,cut+1):
        e=0
        while left%p==0: e+=1;left//=p
        if e:
            orig=out[:]
            for j in range(1,e+1):
                out.extend(x*p**j for x in orig)
    assert left==1 and max(out)==L
    return sorted(out)
def solve(H):
    ds=divisors(H);i=0;count=0; trials=[0,0];overs=[]; dis=[]
    for j,v in enumerate(ds):
        while v-ds[i]>H:i+=1
        for ix in range(i,j):
            u=ds[ix]; h=v-u;count+=1
            # Disjoint: u=last earlier, v=first later.
            A=B=1
            for k in range(1,min(H+1-h,u)+1):
                A=lcm(A,u-k+1); B=lcm(B,v+k-1); trials[0]+=1
                if A==B: dis.append((k,u-k+1,v,A))
            # Overlap: u=last leaving, v=first entering, so d=k+1-h.
            if h<2:continue
            A=B=1
            for k in range(1,min(H,v-1)+1):
                A=lcm(A,v-k); B=lcm(B,u+k)
                if k>=h:
                    trials[1]+=1
                    if A==B:overs.append((k,v-k,u+1,A))
    overs.sort(); dis.sort()
    return ds,count,trials,overs,dis
if __name__=='__main__':
    H=60
    ds,n,tests,oc,dc=solve(H)
    assert not dc
    assert [(u,v,L) for k,u,v,L in oc if k==6]==[(4,5,2520),(6,7,27720),(14,16,1627920)]
    assert [(u,v) for k,u,v,L in oc if k==7]==[(3,4),(5,6),(7,8),(14,15),(21,22),(28,29),(35,36)]
    if "--list" in sys.argv:
        for k,t,v,L in oc: print(f'{k},{t},{v},{L}')
        sys.exit(0)
    digest=sha256()
    for k,t,v,L in oc:digest.update(f'{k},{t},{v},{L}\n'.encode('ascii'))
    print(json.dumps(dict(span_budget=H,first_start_unbounded=True,lcm=ds[-1],divisors=len(ds),close_pairs=n,disjoint_checked=tests[0],overlap_checked=tests[1],disjoint=dc,overlap_count=len(oc),overlap_counts=dict(sorted(Counter(r[0] for r in oc).items())),max_earlier_start=max(r[1] for r in oc),six_and_seven=[r for r in oc if r[0] in (6,7)],all_overlaps_csv_sha256=digest.hexdigest()),indent=1))

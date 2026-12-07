"""Optimize the inherited prime prefix while reserving its remaining rows for a bijection."""
from pathlib import Path
from time import monotonic
import argparse
import json
import numpy as np
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from verify_residues import first_primes, verify

def solve(row, flank, stride):
    k=row['prime_count'];pp=first_primes(k);old=row['residues'];g=row['gap'];seen=0
    # Integer coordinate is 2(index-base), with [−flank*g,(1+flank)*g] enumerated inclusively.
    base=flank*(g//2)
    mask=np.ones((2*flank+1)*(g//2)+1,dtype=np.bool_)
    best=0;bestrow=None
    for j in range(1,k-2):
        p=pp[j];res=(base+old[j]*pow(2,-1,p))%p
        mask[res::p]=False
        i=j+1;m=k-i;q=pp[i]
        if i%stride or m<3:continue
        s=np.flatnonzero(mask)
        r=min(m+1,len(s)-1)
        if r<1:continue
        dif=s[r:]-s[:-r]
        pos=int(np.argmax(dif));H=2*int(dif[pos])
        if H<=best or q*q<=H or m-1<=2*(H//q):continue
        a=2*(int(s[pos])-base);b=a+H
        between=[2*(int(x)-base) for x in s[pos+1:pos+r]]
        best=H;bestrow=i,a,b,between
        seen+=1
    if bestrow is None:return None
    i,a,b,pos=bestrow
    fresh=pp[i:];m=len(fresh);H=b-a
    assignment=pos+[None]*(m-len(pos))
    def good(h,p):
        return h is None or ((h-a)%p and (h-b)%p)
    swaps=0
    for t,p in enumerate(fresh):
        h=assignment[t]
        if good(h,p):continue
        for v,pv in enumerate(fresh):
            if good(h,pv) and good(assignment[v],p):
                assignment[t],assignment[v]=assignment[v],h;swaps+=1;break
        else:raise ArithmeticError("no admissible transposition")
    normalized=[(r-a)%p for r,p in zip(old[:i],pp)]
    for h,p in zip(assignment,fresh):
        assert good(h,p)
        if h is None:
            cand=1 if H%p!=1 else 2
        else:cand=(h-a)%p
        normalized.append(cand)
    cert=dict(prime_count=k,last_prime=pp[-1],gap=H,covered_interval=[1,H-1],residues=normalized)
    result=verify(cert)
    return {'cert':cert,'overview':dict(prime_count=k,old_gap=g,prefix_count=i,first_fresh_prime=pp[i],fresh_rows=m,old_left=a,old_right=b,rank=len(pos)+1,swaps=swaps,record_updates=seen,flank=flank,stride=stride,verified=result)}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('file',type=Path);ap.add_argument('--flank',type=int,default=1);ap.add_argument('--stride',type=int,default=8);ap.add_argument('--out',type=Path,required=True)
    arg=ap.parse_args()
    results=[]
    for row in json.loads(arg.file.read_bytes()):
        start=monotonic();out=solve(row,arg.flank,arg.stride)
        if not out:continue
        results.append(out);print(json.dumps(out['overview']),round(monotonic()-start,2),flush=True)
    arg.out.write_text(json.dumps(results,separators=(',',':'))+'\n')

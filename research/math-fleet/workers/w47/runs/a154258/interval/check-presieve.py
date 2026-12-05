"""Exhaustively reproduce shortlist ranking and prime counts on small controls."""
from math import gcd,isqrt
from pathlib import Path
import json,subprocess,sys
binpath=sys.argv[1];cases=[]
for p,r in ((0,40),(1,41)):
    H,L,M,Q,K=100000,50000,210,157,27
    fib=[1,2]
    while sum(fib[-2:])<=H:fib.append(sum(fib[-2:]))
    xs=sorted({a+b*b for a in fib for b in fib if a+b*b<=H-3 and (a%2 or b%2) and (a+b*b)%2!=p})
    flags=bytearray([1])*(H+1);flags[:2]=b'\0\0'
    for q in range(2,isqrt(H)+1):
        if flags[q]:flags[q*q::q]=bytes((H-q*q)//q+1)
    extra=[q for q in range(2,Q+1) if flags[q] and M%q]
    active=[x for x in xs if gcd(r-x,M)==1]
    scores=sorted(((sum((n-x)%q==0 for q in extra for x in active),n)
                    for n in range(L,H+1) if n%M==r),reverse=True)
    shortlist=scores[:K];counts=[sum(flags[n-x] for x in xs if x<=n-3) for _,n in shortlist]
    lo=min(counts);winner=shortlist[counts.index(lo)][1]
    out=subprocess.check_output([binpath,str(H),str(L),str(M),str(r),str(p),'17',str(Q),str(K)],text=True)
    z=list(map(int,out.splitlines()[-1].split()[1:]))
    assert z==[p,L,H,M,r,len(scores),len(extra),len(active),K,lo,winner,shortlist[0][0],shortlist[-1][0]],(z,scores[:4])
    cases.append(dict(parity=p,screened=len(scores),selected=K,minimum=lo,winner=winner))
print(json.dumps(dict(independent_full_rankings=cases)))

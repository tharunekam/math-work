"""Exact finite test of full homogeneous-layer dominance from common-anchor orbit comparisons."""
from itertools import accumulate
from collections import Counter,defaultdict
from math import factorial,comb
from functools import lru_cache
from pathlib import Path
import sys,json,time
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'structural'))
from transport import partitions,Dinic

@lru_cache(maxsize=50000)
def most_balanced(shape,remove):
    arr=list(shape)
    # Keep min(original_i,t), then distribute leftover single units to
    # eligible capped coordinates. This balances all surviving top exponents.
    target=sum(arr)-remove
    lo,hi=0,max(arr)+1
    while hi-lo>1:
        t=(lo+hi)//2
        if sum(min(x,t) for x in arr)<=target:lo=t
        else:hi=t
    new=[min(x,lo) for x in arr];left=target-sum(new)
    for j in range(left):new[j]+=1
    assert sum(new)==target
    return tuple(new)

@lru_cache(maxsize=50000)
def most_extreme(shape,remove):
    ans=list(shape)
    for j in range(len(shape)-1,-1,-1):
        v=min(ans[j],remove)
        ans[j]-=v;remove-=v
        if not remove:break
    return tuple(ans)

def data(n):
    m=n-1;r=2*m
    req=[]
    for h in range(n):
        for t in range(2):
            a=2*h+t*r
            beta=(2*n+2*h-2*t,)*(m-h)+(2*h-2*t,)*h
            req.append((a,beta,comb(m,h)*n**r))
    sup=defaultdict(int)
    for k0 in range(r+1):
        for sh in partitions(r-k0,length=m):
            p=sh+(0,)*(m-len(sh));lam=tuple(n*v for v in p);b=n*k0
            count=factorial(r)*factorial(m)//factorial(k0)
            for v in p:count//=factorial(v)
            for f in Counter(p).values():count//=factorial(f)
            mask=0
            for j,(a,beta,_) in enumerate(req):
                donor=most_balanced(lam,max(0,a-b))
                need=most_extreme(beta,max(0,b-a))
                if all(l>=z for l,z in zip(accumulate(donor),accumulate(need))): mask|=1<<j
            sup[b,mask]+=count*2**n
    assert sum(sup.values())==n**r*2**n
    return sup,req

def audit(n):
    st=time.monotonic();m=n-1;r=2*m;D=n*r
    sup,req=data(n);cases=[];passed=[]
    for d in range(D+1):
        s=D-d
        caps=Counter()
        for (b,mask),mass in sup.items():
            if b<=d:caps[mask]+=mass*comb(D-b,s)
        dem={i:v*comb(D-a,s) for i,(a,be,v) in enumerate(req) if a<=d}
        L=len(caps);source=L+len(req);sink=source+1
        net=Dinic(sink+1);total=sum(dem.values())
        for i,mass in dem.items():net.add(source,i,mass)
        for j,(mask,v) in enumerate(caps.items()):
            k=len(req)+j
            net.add(k,sink,v)
            for i in dem:
                if mask>>i&1:net.add(i,k,total)
        amount=net.flow(source,sink,total)
        if amount==total:passed.append(d)
        else:cases.append((d,(total-amount)/total))
    print(json.dumps(dict(n=n,mask_b_count=len(sup),passing=passed,failing_count=len(cases),
       first_failing=cases[:1],worst=max(cases,key=lambda z:z[1],default=None),seconds=round(time.monotonic()-st,2))),flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:audit(int(x))

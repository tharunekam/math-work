from collections import Counter
from functools import reduce
from math import gcd,lcm
from sys import argv
def order(m):
    ds=list(range(1,m+1,2)); w=lcm(*ds); co={d:w//d for d in ds}; order=[]
    while len(ds)>1:
        def key(d):
            tail=[co[x] for x in ds if x!=d]
            q=reduce(gcd,tail)//reduce(gcd,tail,co[d])
            return (q, abs(co[d]))
        d=max(ds,key=key);ds.remove(d);order.append(d)
    return order+ds,co
def relations(m):
    ds,co=order(m)
    p=len(ds)
    g=[0]*(p+1);a=[0]*(p+1)
    for i in reversed(range(p)):
        n=co[ds[i]];g[i]=gcd(g[i+1],n);a[i]=a[i+1]+n
    rel=[]
    def go(i,v,flux):
        if abs(v)>a[i] or (g[i] and v%g[i]): return
        if i==p:
            if v==0 and flux>0:yield (flux,tuple(rel))
            return
        d=ds[i];x=co[d];v2=1 if d%4==1 else -1
        yield from go(i+1,v,flux)
        for eps in (1,-1):
            rel.append(eps*d);yield from go(i+1,v+eps*x,flux+eps*v2);rel.pop()
    return go(0,0,0)
if __name__=='__main__':
    from time import monotonic
    for a in argv[1:]:
        m=int(a);t=monotonic(); count=Counter();smalls=[]
        for flux,els in relations(m):
            count[flux]+=1
            if m<46:smalls.append(els)
        print(m,count,monotonic()-t,smalls,flush=True)

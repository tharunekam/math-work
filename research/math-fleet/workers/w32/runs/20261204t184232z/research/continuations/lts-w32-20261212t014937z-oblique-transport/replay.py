from itertools import product
from collections import Counter
from math import prod, gcd
import json

SEEDS = [(29,157,41),(101,541,137),(1009,5153,1117)]
EXTRA = [100049,1000033,10000121,100000037,1000000009,10000000033]

def test(seed,h,control):
    p,q,r = seed
    assert q == 4*p+r
    ps = list(seed)+EXTRA[:h]
    Q=prod(ps)
    N=(5*r,5*(q+4*p))
    if control: N=(3*r-4*(q+4*p),4*r+3*(q+4*p))
    assert all(gcd(N[0]**2+N[1]**2,s)==1 for s in ps[3:])
    u,v,w=Q//p,4*Q//q,8*Q//r
    words=list(product((0,1), repeat=3+h))
    def point(a,color):
        j,k,l,*tail=a
        z=sum(b*(Q//s) for b,s in zip(tail,ps[3:]))
        if color==0:
            return (j*u+k*v+z*N[0],j*u+(1-k)*v+l*w+z*N[1])
        return ((1-j)*u+k*v+z*N[0],j*u+k*v+l*w+z*N[1])
    A=[point(a,0) for a in words]; B=[point(a,1) for a in words]
    assert len(set(A+B))==2*len(words)
    def sq(a,b): return (b[0]-a[0])**2+(b[1]-a[1])**2
    global_f=Counter(); minpin=len(words); maxpin=0; checks=0; selected=set(); selected_collisions=0
    for a,aw in zip(A,words):
        pin=Counter()
        for b,bw in zip(B,words):
            d=sq(a,b); pin[d]+=1; global_f[d]+=1
            for j,s in enumerate(ps):
                want = 0 if j>=2 and aw[j]==bw[j] else 1
                assert (d%s!=0)==bool(want); checks+=1
        minpin=min(minpin,len(pin));maxpin=max(maxpin,max(pin.values()))
        if aw[:3]==(0,0,0):
            for t in product((0,1), repeat=h):
                b=point((0,1,1)+t,1);c=point((1,0,1)+t,1)
                d,e=sq(a,b),sq(a,c)
                assert (d==e)==(not control or tuple(aw[3:])==t)
                if d==e: selected.add(d);selected_collisions+=1
    n=len(words)
    assert selected_collisions==(2**h if control else 4**h)
    assert len(selected)==(1 if control else 3**h)
    return dict(seed=seed,h=h,control=control,n=n,K=len(global_f),minpin=minpin,maxpin=maxpin,maxglobal=max(global_f.values()),selected=len(selected),selected_collisions=selected_collisions,residue_checks=checks,gcd=str(gcd(*global_f)),radius_sq=str(max(x*x+y*y for x,y in A+B)),Q=str(Q))

if __name__=='__main__':
    out=[test(seed,h,c) for seed in SEEDS for h in (0,2,4,6) for c in (False,True)]
    print(json.dumps(out,indent=2))

"""Bound a two-sided Pell orbit by lifting permissible exponent residues at small primes."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import prod,isqrt
from pathlib import Path
from sympy import primerange
import json,sys
from stream_unit import stream_unit
from orbit_sieve import periodic
root=Path(__file__).resolve().parent

def mul(x,y,D,p):
    a,b=x;c,d=y
    return ((a*c+D*b*d)%p,(a*d+b*c)%p)
def power(x,n,D,p):
    a=(1,0)
    while n:
        if n&1:a=mul(a,x,D,p)
        x=mul(x,x,D,p);n//=2
    return a
def admissible(u,h,g,abc,ds,p):
    x=(u-g)*pow(h,-1,p)%p
    for a,d in zip(abc,ds):
        v=(a*x+1)%p
        if v and (d%p==0 or pow(v*d%p,(p-1)//2,p)!=1):return False
    return True

def initial(abc,ds,h,g,D,E,F,u,v,unit_provider=None):
    B=720720
    tabs=[]
    for p in primerange(2,661):
        if unit_provider is None:unit=(E,F)
        elif (h*D*(abc[1]-abc[0]))%p==0:continue
        else:unit=unit_provider(int(p))
        x=periodic(abc,ds,h,g,D,*unit,u,v,int(p))
        if x and B%x[0]==0 and len(x[1])<x[0]:tabs.append((len(x[1])/x[0],int(p),x[0],set(x[1])))
    live=None;used=[]
    for _,p,period,rs in sorted(tabs):
        nxt=[i for s in rs for i in range(s,B,period)] if live is None else [i for i in live if i%period in rs]
        if live is None or len(nxt)<len(live):used.append(p)
        live=nxt
        if not live:break
    return B,sorted(live),used
def run(abc,ds,D,E,F,u,v,h,g,goal,filename,unit_provider=None):
    maxp=170000;primes=set(map(int,primerange(3,maxp+1)))
    B,C,used=initial(abc,ds,h,g,D,E,F,u,v,unit_provider);record=dict(initial=[B,C,used],steps=[])
    print('INITIAL',len(C),C[:15],flush=True)
    assert len(C)<=20000
    @lru_cache(maxsize=18000)
    def norm_unit(p):return (E%p,F%p) if unit_provider is None else unit_provider(p)
    def trial(q):
        bound=B*q;allowed=[(z,j,z+B*j) for z in C for j in range(q)]
        if len(allowed)>180000:return None
        used=[]
        for k in range(2,maxp//q+2,2):
            if B%k:continue
            for sign in (-1,1):
                p=k*q+sign
                if p not in primes or h%p==0 or D%p==0:continue
                if unit_provider is not None and (abc[1]-abc[0])%p==0:continue
                # The finite-field norm-one group has order p-symbol(D,p).
                # Verify the actual unit power as the certificate condition.
                if pow(D%p,(p-1)//2,p)!=(1 if sign==1 else p-1):continue
                unit=norm_unit(p);d=D%p
                # k*q is the norm-one group order at this prime.
                if power(unit,k*q,d,p)!=(1,0):raise ArithmeticError('bad residue order')
                if B%(k*q)==0:continue
                jump=power(unit,B%(k*q),d,p)
                if jump==(1,0):continue
                # For every residue, membership is decided at this prime.
                factors=[(1,0)]
                for _ in range(1,q):factors.append(mul(factors[-1],jump,d,p))
                starts={z:mul((u%p,v%p),power(unit,z%(k*q),d,p),d,p) for z in {s for s,j,t in allowed}}
                nxt=[]
                for z,j,t in allowed:
                    first=mul(starts[z],factors[j],d,p)[0]
                    if admissible(first,h,g,abc,ds,p):nxt.append((z,j,t))
                if len(nxt)<len(allowed):used.append(p);allowed=nxt
                if len(allowed)<=max(1,len(C)):return sorted(t for z,j,t in allowed),used
        if len(allowed)<=max(2,2*len(C)):return sorted(t for z,j,t in allowed),used
        return None
    for rnd in range(5):
        before=B
        for q in list(map(int,primerange(2,1300))):
            if not C or B>goal:break
            if q==2 and B%256==0:continue
            if q>13 and B%q==0:continue
            result=trial(q)
            if result is None:continue
            C,used=result;B*=q;record['steps'].append([q,used,len(C),sha256(','.join(map(str,C)).encode()).hexdigest()])
            print('LIFT',q,len(str(B)),len(C),C[:3],flush=True)
        if before==B or B>goal or not C:break
    record.update(final_modulus=B,final_residues=C,goal=goal)
    (root/filename).write_text(json.dumps(record,separators=(',',':'))+'\n');return record
if __name__=='__main__':
    t=100831;abc=[1,12*t+7,12*t*t+19*t+8];ds=[44814,3388991529,302494];x=403325;D=366011387626;h=2*abc[1];g=1+abc[1];k=abc[1]-1
    E,F,_=stream_unit(D,4*904940+100);u=h*x+g;v=isqrt((u*u-k*k)//D);assert u*u-D*v*v==k*k
    r=run(abc,ds,D,E,F,u,v,h,g,10**201,'exponent-source-100831-1-positive.json')
    print('FINAL',len(str(r['final_modulus'])),r['final_residues'][:10],flush=True)

from itertools import combinations, product
from math import isqrt,gcd,prod
import json

def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def split(p):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p: return a*a-b*b,2*a*b
    raise ValueError(p)
def action(z,k):
    x,y=z
    if k&4: y=-y
    for _ in range(k&3): x,y=-y,x
    return x,y

def compatible(t,u):
    a=dict(t); b=dict(u)
    for k in range(8):
        if all(a[p]==action(b[p],k) for p in a.keys()&b.keys()):
            return tuple((p,action(z,k)) for p,z in u)
    return None

def main():
    primes=[p for p in range(5,400) if p%4==1 and prime(p)][:30]
    seen={}; witnesses=[]; total=0; cross=0; pinned=0; hist={}; unit=0
    for ps in combinations(primes,3):
        Q=prod(ps); rows=[split(p) for p in ps]
        for k,l in product(range(8),repeat=2):
            zs=(rows[0],action(rows[1],k),action(rows[2],l))
            x=sum(z[0]*(Q//p) for z,p in zip(zs,ps)); y=sum(z[1]*(Q//p) for z,p in zip(zs,ps)); D=x*x+y*y
            d=gcd(D,Q*Q); key=D//d,Q*Q//d; t=tuple(zip(ps,zs)); total+=1
            if key==(1,1):unit+=1
            if key in seen:
                for u in seen[key]:
                    if u==t:raise AssertionError('duplicate')
                    cross+=1; shared=len(set(ps)&{p for p,_ in u}); hist[shared]=hist.get(shared,0)+1
                    v=compatible(t,u)
                    if v is not None:
                        pinned+=1
                        if len(witnesses)<20:witnesses.append({'norm':key,'a':t,'b':v,'shared':shared})
                seen[key].append(t)
            else:seen[key]=[t]
    print(json.dumps({'primes':primes,'total':total,'distinct':len(seen),'colliding_pairs':cross,'hist_shared':hist,'pinned_pairs':pinned,'unit':unit,'witnesses':witnesses},indent=2))
if __name__=='__main__':main()

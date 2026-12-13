from itertools import product
from math import isqrt,gcd
import json

def factors(n):
    out=[]; p=2
    while p*p<=n:
        if n%p==0:
            n//=p;out.append(p)
            if n%p==0:return []
        p+=1
    if n>1:out.append(n)
    return out

def trial(q,a,b):
    s=q-1; P=a*a+b*b; m=2*s-a-b
    U=[(a*x-b*y,a*y+b*x,(x+y)%2) for x,y in product(range(-s,s+1),repeat=2)]
    W=[(a*x+b*y,a*y-b*x,(x+y)%2) for x,y in product(range(-s,s+1),repeat=2)]
    V={(x+u,y+v) for x,y,t in U for u,v,r in W if t!=r}
    K=len({x*x+y*y for x,y in V})
    cap=max(0,m)**2*P; radius=isqrt(cap)
    disk={(x,y) for x,y in product(range(-radius,radius+1),repeat=2) if (x+y)%2 and x*x+y*y<=cap}
    assert disk<=V
    return dict(q=q,a=a,b=b,P=P,primes=factors(P),m=m,K=K,V=len(V),disk_vectors=len(disk),disk_labels=len({x*x+y*y for x,y in disk}))

def main():
    rows=[]
    for q in (4,6,8,10,12):
        s=q-1
        for a in range(1,2*s):
            for b in range(1,a+1):
                P=a*a+b*b
                if not (2*s*s<P<4*s*s and (a+b)%2 and gcd(a,b)==1):continue
                fs=factors(P)
                if len(fs)<2 or not all(p%4==1 for p in fs):continue
                rows.append(trial(q,a,b))
    print(json.dumps(rows,separators=(',',':')))
if __name__=='__main__':main()

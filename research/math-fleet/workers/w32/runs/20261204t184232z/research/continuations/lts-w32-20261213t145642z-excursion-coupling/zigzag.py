from itertools import product
from math import isqrt, gcd
import json

def run():
    primes=[29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,233,241,257,269,277,281,293,313,337,349,353,373,389,397,401,409,421,433,449,457,461,509,521,541,557,569,577,593,601,613,617,641,653,661,673,677,701,709,733,757,761,769,773,797,809,821,829,853,857,877,881,929,937,941,953,977,997]
    def gauss(p):
        for x in range(1,isqrt(p)+1):
            y=isqrt(p-x*x)
            if x*x+y*y==p: return x,y
        raise ValueError(p)
    def mul(z,w):
        x,y=z;u,v=w
        return x*u-y*v,x*v+y*u
    rows=[]
    for q in (3,4,5):
        for b in range(1,5 if q==3 else 4):
            for pool in ('small','spaced'):
                ps=[primes[j if pool=='small' else j*j] for j in range(2*b)]
                gs=[gauss(p) for p in ps];P=1
                for p in ps:P*=p
                G=(1,0)
                for z in gs:G=mul(G,z)
                weights=[]
                for (x,y),p in zip(gs,ps):
                    u,v=mul(G,(x*x-y*y,-2*x*y))
                    assert u%p==v%p==0
                    weights.append((u//p,v//p))
                colors=[[],[]]
                for word in product(tuple(product(range(q),range(2))),repeat=b):
                    x=y=0
                    for j,(i,e) in enumerate(word):
                        u,v=weights[2*j];s,t=weights[2*j+1]
                        x+=(i+e)*u+i*s;y+=(i+e)*v+i*t
                    colors[sum(e for i,e in word)%2].append((x,y))
                A,B=colors;n=len(A);D=set();V=set();ma=[];mb=[0]*n
                assert len(set(A+B))==2*n==len(A)+len(B)
                for x,y in A:
                    count=0
                    for j,(u,v) in enumerate(B):
                        dx,dy=x-u,y-v;d=dx*dx+dy*dy;D.add(d);V.add((dx,dy));V.add((-dx,-dy))
                        if d==P:count+=1;mb[j]+=1
                    ma.append(count)
                g=0
                for d in D:g=gcd(g,d)
                R2=max(x*x+y*y for x,y in A+B)
                rows.append(dict(q=q,b=b,pool=pool,primes=ps,n=n,K=len(D),vector_count=len(V),generic_K=((6*q-3)**b-(-(2*q-1))**b)//4-b*q+1,primitive=g==1,minA=min(ma),minB=min(mb),P=str(P),maxR2=str(R2),subperiod=R2<P*P,edges=n*n))
    return rows
if __name__=='__main__':print(json.dumps(run(),indent=2))

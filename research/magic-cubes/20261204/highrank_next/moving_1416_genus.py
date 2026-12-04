"""Exclude genus-zero moving sections from exact reduced cubic-character patterns."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import lcm
from pathlib import Path
import numpy as np


def addition(a,b,p):
    if a is None:return b
    if b is None:return a
    x,y=a
    X,Y=b
    if x==X and (y+Y)%p==0:return None
    m=(3*x*x*pow(2*y,-1,p) if x==X else (Y-y)*pow(X-x,-1,p))%p
    z=(m*m-x-X)%p
    return z,(m*(x-z)-y)%p


def multiply(a,n,p):
    if n<0:return multiply((a[0],-a[1]%p) if a else None,-n,p)
    total=None
    while n:
        if n%2:total=addition(total,a,p)
        n//=2
        if n:a=addition(a,a,p)
    return total


def seed(t,p):
    """Derive all Fermat rows independently via their short Weierstrass curve."""
    d=(t**3-1)%p
    if not t or not d:return
    xy=(12*d*pow(t-1,-1,p)%p,36*d*(t+1)*pow(t-1,-1,p)%p)
    rows=[]
    for index in (1,4,16):
        pt=multiply(xy,index,p)
        if pt is None or pt[0]==0:return
        X,Y=pt
        l=(Y-36*d)*pow(6*X,-1,p)%p
        u=(Y+36*d)*pow(6*X,-1,p)%p
        assert (u**3-l**3)%p==d
        rows.append((l,u))
    (l,u),(L,U),(z,w)=rows
    den=(z**3-L**3)%p
    if not den or not l or not u:return
    v=(z**3-l**3)*pow(den,-1,p)%p
    D=v*(1-v)%p
    if not D:return
    def point(x,y):
        b=v*x**3%p
        X,Y=-4*D*x*y%p,4*D*(2*b-1)%p
        assert (Y*Y-X**3-16*D*D)%p==0
        return X,Y
    P=point(1,1)
    Q1=point(L*pow(l,-1,p)%p,z*pow(l,-1,p)%p)
    Q2=point(U*pow(u,-1,p)%p,w*pow(u,-1,p)%p)
    if Q1[1]==P[1]:return
    neg=(P[0],-P[1]%p)
    return P,Q1,Q2,[addition(Q1,neg,p),addition(Q2,neg,p),multiply(P,3,p)],D


def patterns(p):
    # Every possible reduced divisor of two distinct F_p-rational points is tried.
    root=next(g for g in range(2,p) if pow(g,(p-1)//3,p)!=1)
    log={pow(root,(p-1)//3*k,p):k for k in range(3)}
    char=np.array([-1]+[log[pow(i,(p-1)//3,p)] for i in range(1,p)],dtype=np.int8)
    chars=np.array([[char[(t-a)%p] if a<p else 0 for a in range(p+1)] for t in range(p)])
    forms=[(a,b) for a in range(p+1) for b in range(p+1) if a!=b]
    A,B=map(np.array,zip(*forms))
    result=[]
    for t in range(p):
        x,y=chars[t,A],chars[t,B]
        valid=(x>=0)&(y>=0)
        base=x-y
        result.append(np.r_[np.array([0,1,2],np.int8),
                            np.concatenate([np.where(valid,(base+k)%3,-1) for k in range(3)])])
    return char,result


def prime_test(p,indices,radius,output):
    char,pats=patterns(p)
    observations=[[] for _ in indices]
    orders=set()
    kernel_period=1
    for t in range(p):
        data=seed(t,p)
        if not data:continue
        P,Q1,Q2,K,D=data
        order=p+1+sum(0 if (r:=(x**3+16*D*D)%p)==0 else (1 if pow(r,(p-1)//2,p)==1 else -1) for x in range(p))
        orders.add(order)
        for q in K:
            period=next(j for j in range(1,order+1) if order%j==0 and multiply(q,j,p) is None)
            kernel_period=lcm(kernel_period,period)
        values=[[multiply(q,n,p) for n in range(-radius,radius+1)] for q in K]
        for i,(a,b,c) in enumerate(indices):
            R=P
            for V,n in zip(values,(a,b,c)):
                R=addition(R,V[n+radius],p)
            if R is None or R[1]==P[1]:continue
            val=(R[1]-P[1])*pow(Q1[1]-P[1],-1,p)%p
            observations[i].append((t,int(char[val])))
    stats=Counter()
    survivors=[]
    for idx,obs in zip(indices,observations):
        valid=np.ones(len(pats[0]),dtype=bool)
        length=0
        for length,(t,v) in enumerate(obs,1):
            valid &= pats[t]==v
            if not valid.any():break
        if valid.any():
            survivors.append(idx)
        else:
            stats[length]+=1
            if output:
                print(*idx,p,kernel_period,length,' '.join(f'{t}:{v}' for t,v in obs[:length]),file=output)
    print('prime',p,'group orders',sorted(orders),'kernel period',kernel_period,'incoming',len(indices),
          'excluded',sum(stats.values()),'remaining',len(survivors),'used-values histogram',dict(sorted(stats.items())),flush=True)
    return survivors


if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('radius',type=int);ap.add_argument('--out',type=Path)
    args=ap.parse_args()
    r=args.radius
    forbidden={(0,0,0),(1,0,0),(0,1,0)}
    indices=[t for t in product(range(-r,r+1),repeat=3) if t not in forbidden]
    output=args.out.open('w') if args.out else None
    for p in (43,61,67,79,97,139,163,193,229):
        indices=prime_test(p,indices,r,output)
        if not indices:break
    print('unresolved',indices)
    if output:output.close()

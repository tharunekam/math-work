"""Finite-period obstruction for the complete negative Pell branch at fixed a,e,k."""
from math import gcd,isqrt
from sympy import primerange
from functools import lru_cache
import json,sys

def first(e):
    t=isqrt(e);P=0;Q=1;a=t;h0,h1,k0,k1=0,1,1,0
    while True:
        h,k=a*h1+h0,a*k1+k0;h0,h1,k0,k1=h1,h,k1,k
        P=a*Q-P;Q=(e-P*P)//Q;a=(t+P)//Q
        if Q==1:return h if h*h+1==e*k*k else None

@lru_cache(None)
def sq(m):return {s*s%m for s in range(m)}

def masks(a,e,k,M,primes):
    h=first(e)
    if h is None:return [],0
    keep=set(range(M));used=[]
    for m in primes:
        t=(4*h*h+2)%m;prev=(-h)%m;curr=h%m;init=(prev,curr);ok=[];n=0
        while True:
            if ((k%m)*(1+a*curr))%m in sq(m):ok.append(n)
            prev,curr=curr,(t*curr-prev)%m;n+=1
            if (prev,curr)==init:break
        g=gcd(n,M);good={j%g for j in ok}
        if len(good)==g:continue
        new={i for i in keep if i%g in good}
        if len(new)<len(keep):used.append([m,n,len(new)]);keep=new
        if not keep:break
    return used,len(keep)

if __name__=='__main__':
    primes=[16,9,32,25,27,64,49,81,121,125,128,169,243,256]+list(primerange(3,int(sys.argv[2])))
    rows=[json.loads(l)for f in ['symmetric-thue-17.jsonl','symmetric-thue-65.jsonl']for l in open(f)]
    for a,cs in rows:
        if a<int(sys.argv[1]):continue
        for e,k in sorted({(r[0],r[1]) for r in cs if r[-1]['status']=='timeout'}):
            # A uniform index grid; project out any period factors beyond its modulus.
            for M in [2520,72072,27720,120120,144144,52416,114240,65520]:
                used,left=masks(a,e,k,M,primes)
                if not left:break
            print(json.dumps([a,e,k,M,left,used],separators=(',',':')),flush=True)

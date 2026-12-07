"""Independent dyadic-scaling census, using factorial layers at odd kernels."""
import json,math
from array import array
from functools import lru_cache

def odd(n):return n//(n&-n)
@lru_cache(None)
def table(b):
    m=2**b
    a=array('I',[1])*m
    for i in range(1,m):
        a[i]=a[i-1]*(i if i%2 else 1)%m
    return a
def odd_prefix(n,b):
    m=2**b
    a=table(b)
    return (a[n%m]*(-1 if b==2 and (n//m)%2 else 1))%m
def scaled(t,s,b):
    # F(t*2^s-1) = F(t-1) times successive odd double-factorial layers.
    m=2**b;n=t-1;f=1
    while n:
        f=f*odd_prefix(n,b)%m
        n//=2
    for i in range(1,min(s,b+1)+1):
        f=f*odd_prefix((t<<i)-1,b)%m
    return f
def replay():
    out={}
    for u in range(1,128,2):
        b=next((n for n in range(2,15) if scaled(u,n,n)!=1),None)
        assert b is not None
        passed=[]
        for s in range(1,2**b+1):
            g=u<<s
            if g<=18 and g!=2:continue
            m=min(s+1,b)
            if scaled(u,s,m)==1:
                passed.append(s);continue
            for ell in range((u-1).bit_length(),(u-1).bit_length()+m-1):
                A=ell+s;K=1<<A
                if A<4 or K<=g or (A-1)*(g-2)>=K+A or (K<=256 and g!=2):continue
                strong=min(20,s+1)
                if scaled((1<<ell)+u,s,strong)==scaled(1,A,strong):
                    passed.append(s);break
        out[u]=passed
    return out
if __name__=='__main__':print(json.dumps(replay(),separators=(',',':')))

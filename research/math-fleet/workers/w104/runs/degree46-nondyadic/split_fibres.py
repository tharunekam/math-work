"""Specialize the split two-dimensional derivative map in a small constant field."""
from itertools import product

def field(m,mod):
    q=1<<m
    def mul(x,y):
        s=0
        while y:
            if y&1: s^=x
            x<<=1
            if x&q: x^=mod
            y>>=1
        return s
    return [[mul(x,y) for y in range(q)] for x in range(q)]

T = field(2,7)
def trim(a):
    while a and not a[-1]:a.pop()
    return a

def plus(a,b):
    c=a[:]+[0]*max(0,len(b)-len(a))
    for i,v in enumerate(b):c[i]^=v
    return trim(c)

def times(a,b):
    if not a or not b:return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            tab=T[x]
            for j,y in enumerate(b):
                c[i+j]^=tab[y]
    return trim(c)

def power(a,n):
    z=[1]
    while n:
        if n&1:z=times(z,a)
        a=times(a,a)
        n>>=1
    return z

def scalar(a,c):return trim([T[c][x] for x in a])

def monic(a):return scalar(a,T[a[-1]].index(1)) if a else []

def rem(a,b):
    assert b and b[-1]==1
    a=a[:]; n=len(b)
    while len(a)>=n:
        k=len(a)-n; tab=T[a[-1]]
        for i,x in enumerate(b):a[i+k]^=tab[x]
        trim(a)
    return a

def gcd(a,b):
    a,b=monic(a),monic(b)
    while b:a,b=b,monic(rem(a,b))
    return a

def poly(B,C):
    x=[0,1]; A=plus(power([1,1],11),[B]); B0=plus(power([1,1],11),power(x,11))
    P=power(plus(A,B0),11)
    return plus(plus(times(x,plus(P,power(A,11))),P),scalar(power(B0,11),C))

def ddf(a):
    a=monic(a)
    der=trim([v if i%2==1 else 0 for i,v in enumerate(a)][1:])
    if gcd(a,der)!=[1]:return []
    x=[0,1]; z=x
    d=len(a)-1; counts={}
    for j in range(1,d+1):
        for _ in range((len(T)-1).bit_length()):
            zz=[0]*(2*len(z)-1)
            for i,v in enumerate(z):zz[2*i]=T[v][v]
            z=rem(zz,a)
        h=gcd(plus(z,x),a)
        deg=len(h)-1-sum(k*v for k,v in counts.items() if j%k==0)
        if deg:counts[j]=deg//j
        if sum(k*v for k,v in counts.items())==d:break
    return counts

if __name__=="__main__":
    for m,mod in [(2,7),(3,11),(4,19)]:
        T=field(m,mod)
        for B,C in product(range(2,len(T)),repeat=2):
            f=poly(B,C); ds=ddf(f)
            if ds and all(d%23 for d in ds):
                print(m,B,C,len(f)-1,ds,flush=True)
                break
        else:continue
        break

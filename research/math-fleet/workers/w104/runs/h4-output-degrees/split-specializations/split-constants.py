"""Bound the constant field of the generic splitting cover using squarefree specializations."""
import argparse, json
from math import gcd, lcm
from pathlib import Path
ROOT = Path(__file__).resolve().parent
SQUARE = [sum(((v >> j) & 1) << (2*j) for j in range(8)) for v in range(256)]
def mod(a, f):
    deg=f.bit_length()
    while a.bit_length()>=deg:
        a^=f<<(a.bit_length()-deg)
    return a
def div(a,f):
    q=0;deg=f.bit_length()
    while a.bit_length()>=deg:
        k=a.bit_length()-deg;q^=1<<k;a^=f<<k
    assert a==0
    return q
def pgcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def mul(a,b):
    c=0
    while b:
        c^=a<<( (b&-b).bit_length()-1 );b &= b-1
    return c
def square(a):
    u=0;i=0
    while a:u|=SQUARE[a&255]<<i;a>>=8;i+=16
    return u
def deriv(f):
    z=0
    while f:
        b=f&-f
        if b.bit_length()%2==0:z|=b>>1
        f-=b
    return z
def ddf(f):
    assert pgcd(f,deriv(f))==1
    degrees=[];i=1;y=2
    while 2*i<=f.bit_length()-1:
        y=mod(square(y),f);g=pgcd(f,y^2)
        if g>1:
            a=(g.bit_length()-1)//i
            assert a*i==g.bit_length()-1
            degrees.extend([i]*a);f=div(f,g)
            if f==1:break
            y=mod(y,f)
        i+=1
    if f>1:degrees.append(f.bit_length()-1)
    return degrees
def derivative_poly(d):
    p=1
    for k in range(d.bit_length()):
        if d&(1<<k):p ^= p<<(1<<k)
    return p^(1<<d)
def compose(h,D):
    p=0
    for i in reversed(range(h.bit_length())):p=mul(p,D)^((h>>i)&1)
    return p
def order(d):
    if d==1:return 1
    z=2%d;k=1
    while z!=1:z=2*z%d;k+=1
    return k
def inputs(H):
    for h in range(3,1<<(H+1),2):
        if pgcd(h,deriv(h))==1 and ddf(h)==[h.bit_length()-1]:yield h
def bounds(d,hs):
    D=derivative_poly(d);o=order(d);bound=o;cert=[]
    for h in hs:
        W=compose(h,D)
        if pgcd(W,deriv(W))!=1:continue
        degs=ddf(W);split=lcm(*degs);c=gcd(bound,split)
        if c!=bound:
            from collections import Counter
            cert.append(dict(h=hex(h),degrees=dict(sorted(Counter(degs).items())),lcm=split,bound=c))
            bound=c
        if 2%bound==0:break
    return dict(d=d,zero=o,bound=bound,witnesses=cert)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--max',type=int,default=127);p.add_argument('--h-degree',type=int,default=5);a=p.parse_args()
    hs=list(inputs(a.h_degree));rows=[]
    for d in range(7,a.max+1,2):
        if d%3==0:continue
        row=bounds(d,hs);rows.append(row)
        print(d,row['zero'],row['bound'],len(row['witnesses']),flush=True)
    (ROOT/f'split-constants-{a.max}.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')

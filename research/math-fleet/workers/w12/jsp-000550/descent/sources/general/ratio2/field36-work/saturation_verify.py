"""Verify the six global divisions and local mod-two independence in exact arithmetic."""
from fractions import Fraction
from pathlib import Path
import ast
import json
import math

here=Path(__file__).resolve().parent
f,_,_,curves=json.loads((here.parents[2]/'c'/'ratio2-controls'/'algebra.json').read_text())
degree=len(f)-1
assert degree==15 and f[-1]==1
def decode(v):return tuple(Fraction(t,v[0]) for t in v[1])
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def scale(a,k):return tuple(k*x for x in a)
def mul(a,b):
    c=[0]*(2*degree-1)
    for i,s in enumerate(a):
        if s:
            for j,t in enumerate(b):c[i+j]+=s*t
    for k in range(len(c)-1,degree-1,-1):
        if c[k]:
            for j,v in enumerate(f[:-1]):c[k-degree+j]-=c[k]*v
    return tuple(c[:degree])
one=(1,)+(0,)*(degree-1);zero=scale(one,0)
def square(a):return mul(a,a)
def on(pt,c):
    x,y=pt;a,b,d=c
    return square(y)==add(mul(x,add(b,mul(x,add(a,x)))),d)
def projadd(p,q,a,b):
    x,y=p;s,t=q
    if p==q:
        N=add(add(scale(square(x),3),scale(mul(a,x),2)),b);D=scale(y,2)
    else:
        N=sub(t,y);D=sub(s,x)
    assert D!=zero
    dx=square(D);X=sub(square(N),mul(dx,add(add(a,x),s)))
    Y=sub(mul(N,sub(mul(x,dx),X)),mul(y,mul(D,dx)))
    return X,Y,D
def eq(p,q):
    X,Y,Z=p;A,B,C=q
    return mul(X,square(C))==mul(A,square(Z)) and mul(Y,mul(C,square(C)))==mul(B,mul(Z,square(Z)))
def ev(cs,k,p):
    r=0
    for v in reversed(cs):r=(r*k+v)%p
    return r
def fieldval(v,k,p):return ev(v[1],k,p)*pow(v[0],-1,p)%p
coords={};checks={}
for line in (here/'halves.txt').read_text().splitlines():
    if line.startswith('COORD '):
        i,mask,xx,yy=ast.literal_eval(line[6:]);coords.setdefault(i,[]).append((mask,xx,yy))
for line in (here/'half_rows.txt').read_text().splitlines():
    if line.startswith('CHARS '):
        a,b=line[6:].split(' WITNESSES ');i,_=ast.literal_eval(a);checks[i]=ast.literal_eval(b)
result={}
for i,curve in enumerate(curves,1):
    twist,t0,delta,q,g,cc,raw=curve
    c=list(map(decode,cc));old=[(decode(r[-2]),decode(r[-1])) for r in raw]
    assert all(on(p,c) for p in old)
    masks=[]
    for mask,xx,yy in coords[i]:
        h=decode(xx),decode(yy);assert on(h,c)
        ps=[p for j,p in enumerate(old) if mask>>j&1]
        if mask==1:assert h==ps[0]
        else:
            p=(*ps[0],one) if len(ps)==1 else projadd(*ps,*c[:2])
            assert eq(projadd(h,h,*c[:2]),p)
        masks.append(mask)
    span={0}
    for p,r,root,claimed in checks[i]:
        assert p>2 and all(p%t for t in range(2,math.isqrt(p)+1))
        assert ev(f,r,p)==0 and ev([j*f[j] for j in range(1,len(f))],r,p)
        c2,c4,c6=[fieldval(entry,r,p) for entry in cc]
        assert (root**3+c2*root**2+c4*root+c6)%p==0
        assert (c2*c2*c4*c4-4*c4**3-4*c2**3*c6-27*c6*c6+18*c2*c4*c6)%p
        v=[pow((fieldval(xx,r,p)-root)%p,(p-1)//2,p) for _,xx,_ in coords[i]]
        assert 0 not in v and sum((z==p-1)<<j for j,z in enumerate(v))==claimed
        span.update(z^claimed for z in span.copy())
    assert len(span)==2**len(old)
    result[twist]=dict(masks=masks,good_witnesses=checks[i],mod_two_rank=len(old),old_index=2**(len(old)-1))
print(json.dumps(result,sort_keys=True,indent=2))

"""Recover all difference-one fibers for a chosen output of an inverse-cubic twist."""
import csv,sys
m=21;q=1<<m;mask=q-1;M=q*q-1;poly=q|5
def mult(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a&q:a^=poly
        b>>=1
    return c
def times(x,y):
    a,b,c,d=x&mask,x>>m,y&mask,y>>m;t=mult(a,c);v=mult(b,d)
    return (t^v)|((mult(a^b,c^d)^t)<<m)
def power(x,k):
    z=1
    while k:
        if k&1:z=times(z,x)
        x=times(x,x);k>>=1
    return z
def inv(x):
    assert x
    return power(x,M-1)
piv={}
for j in range(2*m):
    x=1<<j;v=times(x,x)^x
    while v:
        i=v.bit_length()-1
        if i not in piv:piv[i]=(v,x);break
        p,u=piv[i];v^=p;x^=u
assert len(piv)==2*m-1
def AS(y):
    x=0
    while y:
        i=y.bit_length()-1
        if i not in piv:return None
        v,u=piv[i];y^=v;x^=u
    return x
omega=q;assert times(omega,omega)==omega^1
mu=(1,omega,omega^1);d=M//3-1;orig=733007751850;assert orig*2==d
from random import Random
rng=Random(2605)
for i in range(1,2001):
    b=rng.randrange(q+2,M);ib=inv(b);found=set()
    for a in mu:
        for c in mu:
            u=times(ib,b^a^c);v=times(ib,a)
            if not u:roots=[power(v,1<<(2*m-1))]
            else:
                y=AS(times(v,inv(times(u,u))))
                if y is None:continue
                roots=[times(u,y),times(u,y^1)]
            for x in roots:
                if x>1 and power(x,M//3)==a and power(x^1,M//3)==c:
                    assert power(x,d)^power(x^1,d)==b
                    found.add(x)
    if len(found)>=6:
        xs=sorted(x for x in found if x%2==0)[:3];assert len(xs)==3
        target=power(xs[0],orig)^power(xs[0]^1,orig);assert times(target,target)==b
        assert all(power(x,orig)^power(x^1,orig)==target for x in xs)
        print('s,r,d,status,output,x0,x1,x2,inputs_tested');print(1048575,349525,orig,6,target,*xs,'',sep=',');print(f'twisted_output={b} actual_fiber={len(found)} outputs_examined={i}',file=sys.stderr);break
else:raise ValueError('no six-point fiber in chosen outputs')

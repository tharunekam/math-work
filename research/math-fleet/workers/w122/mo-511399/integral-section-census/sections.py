"""The rational group law in the coefficient parameter over Q(x)."""
from sympy.polys.fields import field
from sympy import QQ
K,s=field('s',QQ)
A=(s+1)*s**2;B=(s+1)*(s-2*s**2);C=(s+1)*s*(s-1);D=(s+1)**2

def value(t):return ((A*t+B)*t+C)*t+D

def neg(p):return None if p is None else (p[0],-p[1])

def add(p,q):
    if p is None:return q
    if q is None:return p
    t,y=p;u,z=q
    if t==u:
        if y==-z:return None
        assert y==z
        slope=(3*A*t**2+2*B*t+C)/(2*y)
    else:slope=(z-y)/(u-t)
    v=(slope**2-B)/A-t-u
    return v,-y-slope*(v-t)

seeds=[(K.zero,s+1),(K.one,s+1),(s+3,(1+s)*(1+s*(s+3))),
       (4*(s+1),1+(1+4*(s+1)+(4*s+3)**2)*s/2)]
for t,y in seeds:assert y*y==value(t)

if __name__=='__main__':
    for i,p in enumerate(seeds):
        for j,q in enumerate(seeds[i:],i):
            for sign in (1,-1):
                r=add(p,q if sign==1 else neg(q))
                print(i,j,sign,str(r[0]) if r is not None else 'infinity')

"""Construct and replay original-field witnesses in a quadratic extension of a cubic field."""
import json,sys
from math import gcd

def solve(g,pol,noncube_power=1):
    Q=1<<g
    log=[-1]*Q;exp=[];v=1
    for j in range(Q-1):
        assert log[v]==-1
        log[v]=j;exp.append(v);v<<=1
        if v & Q:v^=pol
    assert v==1
    def mul(x,y):return exp[(log[x]+log[y])%(Q-1)] if x and y else 0
    def inv(x):assert x;return exp[-log[x]%(Q-1)]
    def sq(x):return mul(x,x)
    def cube(x):return mul(sq(x),x)
    art={sq(x)^x:x for x in range(Q)}
    eta=next(x for x in range(Q) if x not in art)
    omega=exp[(Q-1)//3];omega2=sq(omega);ell=exp[noncube_power]
    assert omega^omega2==1 and log[ell]%3!=0
    def km(x,y):
        v=[0]*5
        for i,xi in enumerate(x):
            for j,yj in enumerate(y):
                v[i+j]^=mul(xi,yj)
        for i in (4,3):v[i-3]^=mul(ell,v[i])
        return tuple(v[:3])
    def add(x,y):return tuple(a^b for a,b in zip(x,y))
    zero=(0,0,0);one=(1,0,0)
    def lm(x,y):
        a,b=x;c,d=y;bd=km(b,d)
        return add(km(a,c),tuple(mul(eta,v) for v in bd)),add(add(km(a,d),km(b,c)),bd)
    def power(x,k):
        r=(one,zero)
        for b in bin(k)[2:]:
            r=lm(r,r)
            if b=='1':r=lm(r,x)
        return r
    def la(x,y):return add(x[0],y[0]),add(x[1],y[1])
    def pack(x):return sum(value<<(g*i) for i,value in enumerate(x[0]+x[1]))
    q=Q**3;M=q*q-1
    d=(-Q)%(q-1);d+=(q-1)*(((1-d)*pow(q-1,-1,q+1))%(q+1))
    assert d%(q+1)==1 and d%(q-1)==(-Q)%(q-1) and gcd(d,M)==1
    for s in range(2,Q):
        if s in (omega,omega2):continue
        delta=s^1
        denom=mul(mul(s^omega,sq(s^omega2)),ell)
        acube=mul(mul(cube(s),omega),inv(denom))
        if log[acube]%3:continue
        alpha=exp[log[acube]//3]
        beta=mul(mul(s^omega2,sq(alpha)),inv(mul(s,omega)))
        a,b=mul(sq(beta),ell)^mul(s,alpha),sq(alpha)^mul(s,beta)
        S=mul(mul(a,b),ell)
        v=1^mul(S,inv(sq(delta)))
        if v not in art:continue
        for n in (mul(delta,art[v]),mul(delta,art[v]^1)):
            k=mul(n,inv(sq(s)))^eta
            if k not in art:continue
            z0=mul(s,art[k])
            x=((z0,alpha,beta),(s,0,0))
            pts=set()
            for j in range(3):
                u=power(x,Q**(2*j))
                pts.update((u,la(u,(one,zero))))
            assert len(pts)==6
            ys={la(power(u,d),power(la(u,(one,zero)),d)) for u in pts}
            assert len(ys)==1,(s,alpha,beta,n)
            y=ys.pop()
            assert power(y,Q**2)==y and power(y,Q)!=y
            return dict(base_binary_degree=g,primitive_polynomial=pol,Q=Q,cubic_nonresidue=ell,quadratic_constant=eta,ambient_degree=6*g,ground_shift=g,exponent=d,shift_of_inverse=2*g,trace=s,alpha=alpha,beta=beta,norm=n,z0=z0,output=pack(y),inputs=sorted(map(pack,pts)))
    return None

if __name__=='__main__':
    fields=[(2,7),(4,19),(6,67),(8,285),(10,1033),(12,4179),(14,16427),(16,69643)]
    results=[]
    for g,p in fields:
        row=solve(g,p)
        print('g',g,'success',bool(row),file=sys.stderr,flush=True)
        results.append(row)
    print(json.dumps(results,indent=2))

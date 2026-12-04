"""Exact closure and palette certificate for seven equal diameter turns."""
from itertools import combinations,product
from collections import Counter
from sympy import Poly,cyclotomic_poly,symbols,QQ,isprime

# Integer basis 1,q,...,q^5, where q is a primitive fourteenth root.
Z=(0,)*6
Q=[tuple(int(i==j) for i in range(6)) for j in range(6)]
Q.append((-1,1,-1,1,-1,1))
neg=lambda x:tuple(-v for v in x)
Q.extend([neg(x) for x in Q])
one=Q[0]
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def minus(x,y):return tuple(a-b for a,b in zip(x,y))
def times(x,y):
    v=[0]*6
    for i,a in enumerate(x):
        if not a:continue
        for j,b in enumerate(y):
            if b:
                term=a*b
                for k,c in enumerate(Q[(i+j)%14]):
                    v[k]+=term*c
    return tuple(v)
def adj(x):
    return tuple(sum(a*Q[-i%14][k] for i,a in enumerate(x)) for k in range(6))
def orbit(w):
    full=w+tuple(j^1 for j in w)
    return {tuple(j^mask for j in (full*2)[i:i+7]) for i in range(14) for mask in (0,2)}
def closure(word):
    a=b=Z;c=neg(one)
    for i,j in enumerate(word):
        v=Q[i];vq=Q[i+1]
        if j==0:a=minus(a,v);c=plus(c,v)
        if j==1:a=plus(a,v);c=minus(c,vq)
        if j==2:b=minus(b,vq);c=plus(c,v)
        if j==3:b=plus(b,vq);c=minus(c,vq)
    return a,b,c
def equal_shape(word):
    # q in this local block is the square of a primitive 28th root.
    u=symbols('u');phi=Poly(cyclotomic_poly(28,u),u,domain=QQ)
    def mono(i):return Poly(u**(i%28),u,domain=QQ).rem(phi)
    def bar(v):return sum((c*mono(-j) for (j,),c in v.terms()),mono(0)*0)
    sites=[];p=mono(0)*0
    for i,j in enumerate(word):
        r=mono(2*i);sites.extend((p,p+r))
        e=mono(0)-mono(1) if j in (0,2) else mono(1)-mono(2)
        p=(p+r*e).rem(phi)
    ds={((p-q)*bar(p-q)).rem(phi) for p,q in combinations(sites,2)}
    assert len(ds)>=9
def evaluate(x,base,prime):return sum(v*pow(base,i,prime) for i,v in enumerate(x))%prime
def root(f,z):
    v=Z
    for c in reversed(f):v=plus(times(v,z),c)
    return v
def strip(f,z):
    while len(f)>1 and root(f,z)==Z:
        res=[f[-1]]
        for c in reversed(f[1:-1]):res.append(plus(c,times(res[-1],z)))
        f=tuple(reversed(res))
    return f
def identity_family():
    # All coordinates of this word are P+Q*z. Record squared distances
    # times z, which have degree at most two; z is a nonzero unit number.
    sites=[];a=b=Z
    for i in range(7):
        u=Q[i];sites.extend(((a,b),(plus(a,u),b)))
        if i%2==0:a=plus(a,u);b=minus(b,u)
        else:a=minus(a,Q[i+1]);b=plus(b,u)
    ds=[]
    for (x,v),(y,w) in combinations(sites,2):
        a=minus(x,y);b=minus(v,w)
        d=(times(a,adj(b)),plus(times(a,adj(a)),times(b,adj(b))),times(b,adj(a)))
        if d not in ds:ds.append(d)
    assert len(ds)==12
    prime=100003
    assert isprime(prime)
    base=next(j for j in range(2,prime) if pow(j,7,prime)==prime-1 and j!=prime-1)
    ind=symbols('t')
    def reduce(f):return Poly.from_list([evaluate(c,base,prime) for c in reversed(f)],ind,modulus=prime)
    diffs={(i,j):tuple(minus(a,b) for a,b in zip(ds[i],ds[j])) for i,j in combinations(range(len(ds)),2)}
    moddiff={key:reduce(f) for key,f in diffs.items()}
    checks=0
    for i,j in combinations(range(9),2):
        f=diffs[i,j]
        while f and f[-1]==Z:f=f[:-1]
        for v in (Z,one,Q[1]):f=strip(f,v)
        if len(f)<=1:continue
        F=reduce(f)
        assert F.degree()==len(f)-1
        found=False
        for ids in combinations(range(12),9):
            if all(F.gcd(moddiff[key]).degree()==0 for key in combinations(ids,2)):
                found=True;break
        assert found,(i,j)
        checks+=1
    return checks
def main():
    events=Counter()
    for w in product(range(4),repeat=7):
        if w!=min(orbit(w)):continue
        a,b,c=closure(w)
        det=minus(times(a,adj(a)),times(b,adj(b)))
        n=minus(times(b,adj(c)),times(adj(a),c))
        if det!=Z:
            assert times(n,adj(n))!=times(det,det)
            events['off_unit']+=1
        elif n!=Z:
            events['inconsistent']+=1
        elif a==b==c==Z:
            assert w==(0,1,0,1,0,1,0)
            events['identity']+=1
        elif c==Z and b==neg(times(a,Q[1])):
            equal_shape(w); events['equal_angles']+=1
        else:
            assert a!=Z and plus(plus(a,b),c)==Z and plus(plus(times(a,Q[2]),b),times(c,Q[1]))==Z
            events['zero_side']+=1
    print('closure classes',dict(sorted(events.items())))
    print('identity-family resultant checks',identity_family())
if __name__=='__main__':main()

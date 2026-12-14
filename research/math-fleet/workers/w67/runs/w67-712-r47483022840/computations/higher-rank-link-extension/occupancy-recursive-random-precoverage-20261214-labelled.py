from fractions import Fraction as F
from math import factorial
from collections import defaultdict

def comp(n,q):
    if q==1:
        yield (n,)
        return
    for i in range(n+1):
        for x in comp(n-i,q-1):
            yield (i,)+x

def prof(a):
    return tuple(sorted((v for v in a if v),reverse=True))

def exact(r,q,p,d,A,B,missing,target,t):
    def rate(a):
        s=sum(v>0 for v in a)
        h=a.count(1)
        return p**s*d**(r-s)*A**h*B**(r-h)
    def mark(a):
        return t if prof(a)==target else F(0)
    result=F(0)
    count=inc=0
    for a in comp(r,q):
        if len(prof(a))==1 or prof(a) in missing or mark(a)==1:
            continue
        ra=rate(a)
        poly={0:F(1)}
        used=set()
        for i in range(q):
            b=list(a)
            b[i]+=1
            children=[]
            for j,v in enumerate(b):
                if v:
                    c=b.copy()
                    c[j]-=1
                    children.append(tuple(c))
            if any(prof(c) in missing for c in children):
                continue
            others=set(children)-{a}
            assert len(others)==len(children)-1 and not used.intersection(others)
            used.update(others)
            inc+=1
            E=sum(rate(c) for c in others)
            Q=F(1)
            for c in others:
                Q*=1-mark(c)
            z=defaultdict(F)
            for e,v in poly.items():
                z[e]+=v
                z[e+E]-=Q*v
            poly=z
        J=(1-mark(a))*sum((v*F(ra,ra+e) for e,v in poly.items()),F(0))
        den=1
        for v in a:
            den*=factorial(v)
        assert factorial(r)%den==0
        result+=factorial(r)//den*J
        count+=1
    return result/(q**r-q),count,inc

S=10**50
for r,q,p,d,A,B,miss,targ in [(5,7,1,4,1,1,{(4,1),(3,2)},(1,)*5),(6,9,1,2,4,5,{(5,1),(2,2,2)},(1,)*6)]:
    vals=[]
    for t in [F(0),F(1,4),F(1)]:
        v,c,i=exact(r,q,p,d,A,B,miss,targ,t)
        vals.append(v)
        print(r,q,str(t),v.numerator*S//v.denominator,c,i)
    assert vals[1]>max(vals[0],vals[2])
assert max((F(6*(q-2),q*q+q+1),q) for q in range(2,100))==(F(18,31),5)
print("r4 restricted optimum",F(18,31))

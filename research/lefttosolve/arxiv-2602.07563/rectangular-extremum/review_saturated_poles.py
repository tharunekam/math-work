"""Exact leading Laurent jets from the original matching equations, plus the row identity."""
from fractions import Fraction as F
from math import factorial, prod
from hashlib import sha256
import json

def matching_jet(k,m,u):
    # Coordinate e = 1-u'/u. Each value stores a pole order upper bound and
    # the corresponding exact leading coefficient. No ghost/residual identities are used.
    c={(0,0):(0,F(1))}
    z=m*u
    for i in range(1,k+1):
        for j in range(i+1):
            if j<i:
                delta=(m-j)*i-(i-j)*z
                edge=[(F(i),(i-1,j))]
                if j:
                    edge.extend([((i-j+1)*(m-j)*z,(i,j-1)),((m-j)*i,(i-1,j-1))])
            else:
                delta=F(i)
                edge=[(z,(i,j-1)),(F(i),(i-1,j-1))]
            power=max(c[b][0] for _,b in edge)
            num=sum(w*c[b][1] for w,b in edge if c[b][0]==power)
            c[i,j]=(power,num/delta) if delta else (power+1,num/((i-j)*z))
    order,lead=c[k,k]
    return order, (1-u)**k*lead

def verify(k,a):
    m=k+a
    q=k-2
    l=1+a/(m*(k-1))
    r=1+(a+1)/(m*q)
    poles=sorted(1+s*(a+b)/(m*(k-s-b)) for s in range(1,k) for b in range(k-s))
    assert poles[0]==l and poles[1]==r and poles.count(l)==1 and poles.count(r)==1+(a==1)
    first=F(k-1,m*a)**(k-1)*prod(m-s for s in range(2,k+1))
    assert matching_jet(k,m,l)==(1,first)
    if a==1:
        second=F(factorial(k),k+1)*F(k-2,k*(k+1))**(k-2)*(k-1)**(k-3)
        assert matching_jet(k,m,r)==(2,second)
    else:
        W=F(1); prefix=F(1); gross=F(0); positive=F(0)
        for s in range(2,k+1):
            T=k-s
            D=lambda t:s+t-r*m*t/(m-s)
            A=F(s*(s-1),m)/D(T)*F(s-1,s)**T
            g=F(s,s-1)*D(T)/D(T-1)
            h=F(m-s+1+T,s-1)+F(T*s,s-1)/D(T-1)
            fs=F(T*(T-1),s)
            fp=F(T*(T+1),s-1)
            skip=F(m-s+1,s-1)
            assert h+g*fs-fp==skip and skip>0
            W*=A;gross+=prefix*h;positive+=prefix*skip;prefix*=g
        assert gross-q*(q+1)==positive>0
        second=W*(q+1)**(q-1)*positive
        assert matching_jet(k,m,r)==(1,second)
    return [str(first),str(second)]

if __name__=='__main__':
    surpluses=[F(1),F(10001,10000),F(10,9),F(3,2),F(2),F(3),F(7),F(31)]
    records={(k,str(a)):verify(k,a) for k in range(3,22) for a in surpluses}
    table=json.dumps([[*key,*v] for key,v in records.items()],separators=(',',':')).encode()
    print(json.dumps(dict(ranks=[3,21],surpluses=list(map(str,surpluses)),cases=len(records),
         independent_matching_jets=2*len(records),exact_table_sha256=sha256(table).hexdigest()),indent=2))

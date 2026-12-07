"""Check field-escape and product dimensions on a genuinely nested tower."""
from itertools import combinations_with_replacement
from math import comb
from random import Random
import json


class Tower:
    def __init__(self,p,depth):
        self.p=p
        self.lower=Tower(p,depth-1) if depth else None
        self.k=2**depth
        self.q=p**self.k
        if self.lower:
            low=self.lower
            squares={low.mul(x,x) for x in range(low.q)}
            self.gamma=next(x for x in range(1,low.q) if x not in squares)
    def add(self,x,y):
        if not self.lower:
            return (x+y)%self.p
        f=self.lower; n=f.q
        return f.add(x%n,y%n)+n*f.add(x//n,y//n)
    def mul(self,x,y):
        f=self.lower
        if not f:
            return x*y%self.p
        n=f.q
        a,b,c,d=x%n,x//n,y%n,y//n
        return (f.add(f.mul(a,c),f.mul(self.gamma,f.mul(b,d))) +
                n*f.add(f.mul(a,d),f.mul(b,c)))


def digits(x,p,k):
    out=[]
    for _ in range(k):
        out.append(x%p); x//=p
    assert not x
    return out


def rank(vs,p):
    piv={}
    for v in vs:
        v=list(v)
        for i,a in enumerate(v):
            if not a:
                continue
            if i not in piv:
                inv=pow(a,-1,p)
                piv[i]=[x*inv%p for x in v]
                break
            row=piv[i]
            for j in range(i,len(v)):
                v[j]=(v[j]-a*row[j])%p
    return len(piv)


def check(p,depth,h):
    f=Tower(p,depth); rng=Random(p*11+h)
    k=f.k
    table=[]
    for m in range(1,k+1):
        basis=[p**j for j in range(m)]
        dims=[]
        for degree in range(1,h+1):
            rows=[]
            for factors in combinations_with_replacement(basis,degree):
                z=1
                for x in factors:
                    z=f.mul(z,x)
                rows.append(digits(z,p,k))
            dims.append(rank(rows,p))
        cap=sum(dims)
        assert cap <= (2*h-1)*m
        if m>1 and ((m-1)&(m-2))==0:
            assert cap == m+2*(m-1)*(h-1)
        records=[]
        points=range(p**m) if m<=4 else rng.sample(range(p**m),140)
        for x in points:
            z=1; row=[]
            for j in range(h):
                z=f.mul(z,x)
                row+=digits(z,p,k)
            records.append(row)
        assert rank(records,p)==cap
        table.append(dict(rankDimension=m,powerDimensions=dims,momentSpan=cap,
                          testedParameterInputs=len(records)))
    return dict(p=p,fieldDegree=k,h=h,flag=table)


reports=[check(5,3,h) for h in (2,3,4)]
polynomial=[]
for h in (2,3,4,5):
    for m in range(1,13):
        dim=[len({sum(vs) for vs in combinations_with_replacement(range(m),j)})
             for j in range(1,h+1)]
        assert dim==[j*(m-1)+1 for j in range(1,h+1)]
        polynomial.append((h,m,dim))
print(json.dumps({'quadraticTowers':reports,'polynomialFlags':len(polynomial)},indent=2))

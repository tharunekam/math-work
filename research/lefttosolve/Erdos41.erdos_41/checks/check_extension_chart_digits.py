"""Finite field and integer checks for ExtensionChartPrefixPrice.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, isqrt
from random import Random
import json


class Field:
    def __init__(self, p, parent=None):
        self.p = p
        self.parent = parent
        self.order = p if parent is None else parent.order**2
        if parent is not None:
            squares = {parent.mul(x,x) for x in range(parent.order)}
            self.nonresidue = next(i for i in range(1,parent.order) if i not in squares)

    def add(self,x,y):
        if self.parent is None:
            return (x+y)%self.p
        f = self.parent
        t = f.order
        return f.add(x%t,y%t) + t*f.add(x//t,y//t)

    def mul(self,x,y):
        if self.parent is None:
            return x*y%self.p
        f = self.parent
        t = f.order
        a,b,c,d=x%t,x//t,y%t,y//t
        return (f.add(f.mul(a,c),f.mul(self.nonresidue, f.mul(b,d)))
                +t*f.add(f.mul(a,d), f.mul(b,c)))


def digits(a,p,d):
    ds=[]
    for _ in range(d):
        ds.append(a%p)
        a//=p
    assert not a
    return ds


def pack(ds,b):
    ans=0
    for x in reversed(ds):
        ans=ans*b+x
    return ans


def price(row,h):
    return max(Fraction(z-row[0],i**h) for i,z in enumerate(row,1))


def window(row,H):
    i=0; largest=0
    for j,v in enumerate(row):
        while v-row[i]>H:
            i+=1
        largest=max(largest,j-i+1)
    return largest


def sum_check(row,h):
    sums={sum(items) for items in combinations_with_replacement(row,h)}
    assert len(sums) == comb(len(row)+h-1,h)
    return len(sums)


def check(p,d,h):
    rng=Random(p*1000+d*10+h)
    base=Field(p)
    middle=base if d==1 else Field(p,base)
    assert middle.order==p**d
    field=Field(p,middle)
    t=middle.order; q=field.order; D=2*h*d
    B=h*(p-1)+1
    H=B**((2*h-1)*d)
    basis=[]
    for x in range(q):
        powers=[x]
        for _ in range(2,h+1):
            powers.append(field.mul(powers[-1],x))
        # In each half the linear coordinate is most significant.
        ranks=powers[1:]+powers[:1]
        basis.append(sum((digits(z%t,p,d) for z in ranks),[]) +
                     sum((digits(z//t,p,d) for z in ranks),[]))
    row=sorted(pack(v,B) for v in basis)
    exact_price=price(row,h)
    pred=Fraction(H,t**h)
    assert exact_price<=2*pred
    assert row[t]>=H
    assert max(pack(digits(j,p,d),B)-j**h for j in range(t)) == 0
    length=min(q,105)
    sample=sorted(rng.sample(row,length)) if length<q else row
    tested=sum_check(sample,h)
    cases=0; max_count=0
    for r in range(1,2*d+1):
        for iteration in range(16):
            matrix=[v[:] for v in basis]
            for _ in range(3*D):
                i,j=rng.sample(range(D),2)
                c=rng.randrange(1,p)
                for vec in matrix:
                    vec[i]=(vec[i]+c*vec[j])%p
            rng.shuffle(matrix)
            hist=Counter(tuple(v[-r:]) for v in matrix)
            max_count=max(max_count,max(hist.values()))
            cap=Fraction(q,p**r)+(h-1)*isqrt(q)
            assert max(hist.values())<=cap
            Q=2*h*p+1
            # Coordinate choice of representatives depends on the entire field point.
            shifted=sorted(pack([z+p*((sum(v)+i+k)%2) for k,z in enumerate(v)],Q)
                           for i,v in enumerate(matrix))
            assert window(shifted,Q**(D-r))<=2*cap
            cases+=1
    return dict(characteristic=p,subfieldDegree=d,order=h,fieldSize=q,guard=B,
                auditedHsumSites=length,integerHsumCount=tested,randomDigitFlags=cases,
                maximalObservedFlagFibre=max_count, actualWorstPrefixPrice=str(exact_price),
                predictedScale=str(pred),firstOutsideSubfield=row[t])


print(json.dumps({'examples':[check(*params) for params in
                             [(5,1,2),(5,1,3),(7,1,3),(11,1,3),(5,2,2),(5,2,3)]]},indent=2))

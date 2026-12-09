from fractions import Fraction
from math import lcm
from collections import Counter

def value(coeff, x):
    total = 0
    for c in reversed(coeff):
        total = total*x + c
    return total

def triangular(coeff):
    full = [Fraction(0) for i in range(2*len(coeff)-1)]
    for i,p in enumerate(coeff):
        full[i] += p/2
        for j,s in enumerate(coeff):
            full[i+j] += p*s/2
    return full

def difference(n):
    dec = str(n)
    return sum((10**j)*abs(int(a)-int(b)) for j,(a,b) in enumerate(zip(dec[-2::-1],dec[::-1])))

def finite_check(label,nco,pco,phase):
    vals=[]
    m=len(nco)-1
    q=lcm(*(c.denominator for c in nco))
    A=[int(c*q) for c in nco]
    k0,h=phase
    for j in range(m+4):
        k=k0+h*j
        X=10**k
        if pco is not None:
            assert value(pco,X).denominator==1
        n=value(nco,X); assert n.denominator==1 and n>=0
        n=int(n)
        c=[0]*(m+2)
        for i in range(1,m+1):
            high=value(A[i:],X)
            low=value(A[:i],X)
            c[i]=high%q
            if not c[i] and low<0:
                c[i]=q
            assert n//X**i==(high-c[i])//q
        blocks=[(c[i+1]*X+A[i]-c[i])//q for i in range(m+1)]
        digits=str(blocks[-1])+''.join(str(w).zfill(k) for w in reversed(blocks[:-1]))
        assert int(digits)==n and all(0<=w<X for w in blocks)
        vals.append((10**(h*j),difference(n)))
    # Interpolate first m+1 exact values using Newton divided differences
    # in the independent variable 10^(hj), then check three remaining values.
    x=[a for a,b in vals[:m+1]]
    y=[Fraction(b) for a,b in vals[:m+1]]
    for i in range(1,m+1):
        for j in range(m,i-1,-1):
            y[j]=(y[j]-y[j-1])/(x[j]-x[j-i])
    degree=max((i for i,u in enumerate(y) if u),default=-1)
    for v,expected in vals[m+1:]:
        acc=Fraction(0)
        for i in range(m,-1,-1):acc=y[i]+(v-x[i])*acc
        assert acc==expected
    return label,phase,degree,len(vals)
general=[
 ('zero internal block',[-3,-1,1,3],3,[(3,3)]),
 ('nonordinary phase',[-60,6,-10,1],7,[(6,6),(7,6),(9,6)]),
 ('borrow at integer top',[-1,-1,0,1],1,[(4,1)]),
 ('borrow at half',[-2,0,0,1],2,[(4,1)]),
]
indexes=[
 ('sevenths',[-3,2,1],7,[(42,42),(46,42)]),
 ('zero endpoint',[1,2],3,[(6,3)]),
 ('smooth and nonsmooth denominator',[-4,1],12,[(6,3)]),
]
cases=[]
for label,num,den,phases in general:
    nc=[Fraction(t,den) for t in num]
    cases.extend(finite_check(label,nc,None,phase) for phase in phases)
for label,num,den,phases in indexes:
    pc=[Fraction(t,den) for t in num]
    cases.extend(finite_check(label,triangular(pc),pc,phase) for phase in phases)
for row in cases:print(*row)
print('sample exponents',sum(v[3] for v in cases),'heldout',3*len(cases))

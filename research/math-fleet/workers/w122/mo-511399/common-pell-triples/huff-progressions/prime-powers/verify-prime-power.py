import itertools
import json
import math
from fractions import Fraction
import sympy as sp

def factors(x):
    return [int(p)**e for p,e in sp.factorint(x).items()]

def check(a,b,c,x,y,components):
    s=a+b+c
    delta=s*s-4*(a*b+a*c+b*c)
    T=8+4*s*x-delta*x*x
    assert (8*y-T)*(8*y+T)==x**3*(64*a*b*c+8*s*delta-delta**2*x)
    assert y*y==(1+a*x)*(1+b*x)*(1+c*x)
    for n in components:
        cap=3 if n%2 else (1 if s%2==0 else 6)
        assert n**3<cap*c*c*x*x
        if c==a+b:
            m=x//n
            scale=1 if n%2 or (a*b)%2==0 else 4
            difference=n*n-scale*a*b*m*m
            assert difference<=0 or difference*difference<=4*scale*(1+c*x)
            if n==x:assert x<c

def pade(a,b,c,k):
    coefficients=[1]
    F=[1,a+b+c,a*b+a*c+b*c,a*b*c]
    for i in range(1,k):
        rhs=(F[i] if i<4 else 0)-sum(coefficients[j]*coefficients[i-j] for j in range(1,i))
        coefficients.append(Fraction(rhs,2))
    Adegree,Bdegree=(k+1)//2,(k-2)//2
    rows=[]
    for i in range(k):
        row=[4**i*int(i==j) for j in range(Adegree+1)]
        row.extend(-4**i*coefficients[i-j] if i>=j else 0 for j in range(Bdegree+1))
        assert all(int(v)==v and abs(v)<=(12*c)**k for v in row)
        rows.append(list(map(int,row)))
    solutions=sp.Matrix(rows).nullspace()
    Z=sp.Symbol('x')
    fp=sum(coeff*Z**i for i,coeff in enumerate(F))
    controls=[]
    for vector in solutions:
        vector=vector*sp.ilcm(*(z.q for z in vector))
        aa=sum(vector[i]*Z**i for i in range(Adegree+1))
        bb=sum(vector[i+Adegree+1]*Z**i for i in range(Bdegree+1))
        norm=sp.Poly(aa**2-bb**2*fp,Z)
        assert not norm.is_zero
        common=int(aa.subs(Z,0)==0 and bb.subs(Z,0)==0)
        assert min(mon[0] for mon,cf in norm.terms())>=k+common
        assert norm.degree()<=k+1
        if common:
            assert aa.coeff(Z,1)==bb.coeff(Z,1)!=0
        controls.append([k,common,int(norm.degree()),int(min(mon[0] for mon,cf in norm.terms()))])
    return controls

if __name__=='__main__':
    terms=[factors(x) for x in range(1,2049)]
    models=marks=plane=exceptional=0
    for a,b,c in itertools.combinations(range(1,31),3):
        models+=1
        for x,components in enumerate(terms,1):
            y=math.isqrt((1+a*x)*(1+b*x)*(1+c*x))
            if y*y==(1+a*x)*(1+b*x)*(1+c*x):
                marks+=1;plane+=c==a+b
                check(a,b,c,x,y,components)
    for a,b,c in itertools.combinations(range(1,101),3):
        t=c-b-a;delta=t*t-4*a*b
        if t<=0 or delta==0:continue
        q,r=divmod(8*t*(t+2*a)*(t+2*b),delta**2)
        if r:continue
        yy=8+4*(a+b+c)*q-delta*q*q
        assert yy%8==0
        ns=factors(q);assert all(n<c*c for n in ns)
        check(a,b,c,q,abs(yy)//8,ns);exceptional+=1
    shapes=[(1,2,3),(1,4,9),(2,3,10),(1,5,26),(1,2,53),(8,11,820091)]
    pad=[[list(shape),[v for k in range(3,17) for v in pade(*shape,k)]] for shape in shapes]
    print(json.dumps({'box':[30,2048],'models':models,'candidate_inputs':models*2048,'verified_marks':marks,'sum_plane_marks':plane,'positive_osculating_integral_cases_c_le_100':exceptional,'pade':pad},separators=(',',':')))

#!/usr/bin/env python3
from math import prod, isqrt
from fractions import Fraction
import json

# Coefficients in ascending order; exact integer arithmetic only.
Y=[1,0,504]
N=[504,0,452*1008,0,452*504**2]
forms=[[0,1],Y,[1,0,252],[1,0,336],[1,0,1008],[-1,12],[1,12],[11,0,1008],[N[0]-1,*N[1:]],[N[0]-3,*N[1:]],[-1,0,1008],[5,0,1008],[-1,0,504],[1,0,168]]
E={2:3,11:4,13:4,17:4,19:4,79:3,127:3,1619:3,7290359:3}

def fac(x):
    assert x>0
    out={}; d=2
    while d*d<=x:
        while x%d==0:
            out[d]=out.get(d,0)+1;x//=d
        d+=1 if d==2 else 2
    if x>1:out[x]=1
    return out

def ev(f,x): return sum(c*x**i for i,c in enumerate(f))
def numerator(f,d): return sum(c*d**(len(f)-1-i) for i,c in enumerate(f))
def val(x,q):
    assert x!=0
    k=0
    while x%q==0:x//=q;k+=1
    return k

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c

def powpoly(a,n):
    v=[1]
    for _ in range(n):v=mul(v,a)
    return v

def np(h):return ev(N,h)
def F(d,h):return (d*d*h*h-1)*(252+d*d*(252*h*h+1))
def A(k):return prod((4*k+21)//(q.bit_length()-1)+1 for q in E)

assert all(fac(q)=={q:1} for q in E)
contents=[]; d2_factors=[]
for f in forms:
    f2=fac(numerator(f,2));d2_factors.append(sorted(f2.items()))
    content={q:val(numerator(f,E.get(q,2)),q) for q in set(E)|set(f2)}
    contents.append({q:e for q,e in content.items() if e})

# Exact factorization of all eight selected shifts.
identities=[(1,1,[(8,1)]),(3,1,[(9,1)]),(52,452,[(1,2)]),(165,339,[(3,1),(4,1)]),(504,455616,[(0,2),(2,1)]),(1069,113,[(10,1),(11,1)]),(1860,1356,[(12,1),(13,1)]),(9205,791,[(5,1),(6,1),(7,1)])]
budgets=[]
for j,c,fs in identities:
    f=[c]; core=fac(c); variable=1
    for i,e in fs:
        f=mul(f,powpoly(forms[i],e))
        for q,v in contents[i].items():core[q]=core.get(q,0)+e*v
        variable*=e+1
    assert f==[N[0]-j,*N[1:]]
    tau=prod(e+1 for e in core.values())*variable
    assert tau<=j+2
    budgets.append([j,tau,j+2])
assert contents[0]=={} and contents[1]=={13:1} and contents[2]=={}
wheel=[]
for q,e in [(2,3),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)]:
    m=q**e;x=pow(E.get(q,2),-1,m);r=np(x)%m
    assert r==(15 if q==17 else 0)
    wheel.append([m,x,r])

# Independent check of the two rational irreducibility certificates.
quartics=[]
for i,q,a,b in [(8,19,4,10),(9,5,3,3)]:
    f=forms[i]; inv=pow(f[-1],-1,q); red=[c*inv%q for c in f]
    assert red==[b,0,a,0,1]
    roots=[x for x in range(q) if ev(red,x)%q==0]
    factors=[(u,v,w) for u in range(q) for v in range(q) for w in range(q) if (v+w-u*u-a)%q==0 and u*(w-v)%q==0 and (v*w-b)%q==0]
    assert not roots and not factors
    quartics.append([q,a,b,len(roots),len(factors)])

# Verify all small blocks. The bound is deliberately conservative;
# no factoring of F_2(h) is needed.
worst=Fraction(0);worst_h=0
for h in range(1,1<<14):
    b=96768*h*h*prod(val(F(d,h),q)+1 for q,d in E.items())
    assert b<=np(h)+2
    ratio=Fraction(b,np(h)+2)
    if ratio>worst:worst=ratio;worst_h=h
# Each denominator is monotone in k; bound one-step growth at k=14.
L=[q.bit_length()-1 for q in E]
ratio=prod(Fraction(77//l+1+(4+l-1)//l,77//l+1) for l in L)
assert ratio<3<4
assert 96768*A(14)<452*504**2*2**28
# Elementary inequalities: F_2 <= 5056 h^4 < (72 h^2)^2;
# F_d < 2^(4k+21) for 2^k<=h<2^(k+1), d<=4.
assert 4*(1008+256)<72**2
assert 16*4*(252+16*(252*4+1))<2**21
print(json.dumps({'base_contents':[sorted(c.items()) for c in contents], 'budgets':budgets,'wheel':wheel,'quartic_tests':quartics,'finite_checks':(1<<14)-1,'worst_h':worst_h,'worst_fraction':[worst.numerator,worst.denominator],'logs':L,'A14':A(14),'ratio':[ratio.numerator,ratio.denominator],'tail_base':[str(96768*A(14)),str(452*504**2*2**28)]},separators=(',',':')))

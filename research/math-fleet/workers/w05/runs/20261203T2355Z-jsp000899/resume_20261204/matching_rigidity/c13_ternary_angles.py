"""Exact rational resultants for the rank systems of the surviving C13 words."""
from collections import defaultdict
from functools import lru_cache
from itertools import permutations,product
from pathlib import Path
import sympy as sp

x,y,z=VARIABLES=sp.symbols("x y z")
def four_step(triple):
    a,b,c=(VARIABLES[i] for i in triple)
    return ((a+c-2*a*b*c)**2+b*b*(c-a)**2)/((1+a*a)*(1+b*b)*(1+c*c))
@lru_cache(None)
def factors(a,b):
    lhs=four_step(a)
    rhs=VARIABLES[b]**2/(1+VARIABLES[b]**2) if isinstance(b,int) else four_step(b)
    numerator=sp.cancel(lhs-rhs).as_numer_denom()[0]
    assert numerator!=0
    return tuple(f for f,_ in sp.factor_list(numerator)[1])
def systems(word):
    w=[int(c) for c in word]*2
    triples=sorted({(min(w[i],w[i+2]),w[i+1],max(w[i],w[i+2])) for i in range(13)})
    for rs in product(*(range(2+t[2],5) for t in triples)):
        labelled=list(zip(triples,rs))
        if any(u[0]<=v[0] and u[2]<=v[2] and u[1]>=v[1] and a>=b
               for (u,a),(v,b) in permutations(labelled,2)):continue
        top=next(p for p,k in labelled if k==4)
        yield tuple((p,k-1 if k<4 else top) for p,k in labelled if p!=top)

@lru_cache(None)
def one_sign(f,variables):
    if not f:return False
    poly=sp.Poly(f,*variables)
    def consistent(p):
        return all(c>=0 for c in p.coeffs()) or all(c<=0 for c in p.coeffs())
    if consistent(poly):return True
    # Onto 0 < v_1 < ... < v_j < 3/5 by cumulative positive barycentric weights.
    den=5*(1+sum(variables))
    numerators=[3*sum(variables[:i]) for i in range(1,len(variables)+1)]
    degree=poly.total_degree()
    lifted=sum(c*sp.prod(n**e for n,e in zip(numerators,exponents))*den**(degree-sum(exponents))
               for exponents,c in poly.terms())
    return consistent(sp.Poly(lifted,*variables))

def linear_pivot(system):
    options=[]
    for a,b in system:
        active=[f for f in factors(a,b) if not one_sign(f,VARIABLES)]
        branches=[]
        for f in active:
            for v in VARIABLES:
                if sp.degree(f,v)!=1:continue
                d,c=sp.Poly(f,v).all_coeffs()
                if one_sign(d,VARIABLES) or one_sign(c,VARIABLES):
                    branches.append((v,(d,c)))
                    break
            else:break
        else:
            cost=sum(sp.count_ops(d)+sp.count_ops(c) for _,(d,c) in branches)
            options.append((cost,a,b,branches))
    assert options
    return min(options,key=lambda opt:(opt[0],str(opt)))

@lru_cache(None)
def substitute(f,v,n,d):
    poly=sp.Poly(f,v)
    return sum(c*n**j*d**(poly.degree()-j) for (j,),c in poly.terms()).expand()
@lru_cache(None)
def angle_sum(counts):
    real,imag=1,0
    for n,v in zip(counts,VARIABLES):
        for _ in range(n):real,imag=(real-v*imag).expand(),(imag+v*real).expand()
    return real
@lru_cache(None)
def resultant(f,g,drop,keep):
    if f==g:return sp.Poly(0,keep,domain=sp.QQ)
    return sp.Poly(sp.resultant(f,g,drop),keep,domain=sp.QQ)
def possible(f,v):
    if f.is_zero:return True
    f=f.sqf_part()
    forbidden=v*(3*v**2-1)
    if v==x:forbidden*=8*v-1
    f=f.exquo(f.gcd(sp.Poly(forbidden,v,domain=sp.QQ)))
    return f.count_roots(0,sp.Rational(1,8) if v==x else sp.Rational(3,5))>0

def run():
    words=Path(__file__).with_name("c13_ternary_words.txt").read_text().splitlines()
    assert len(words)==len(set(words))==52
    grouped=defaultdict(set)
    total=0
    for word in words:
        for eqs in systems(word):
            grouped[eqs].add(tuple(word.count(str(i)) for i in range(3)))
            total+=1
    assert len(grouped)==33
    linear=0;projected=0;angle_checks=0
    for system,counts in grouped.items():
        _,aa,bb,branches=linear_pivot(system)
        for v,(d,c) in branches:
            linear+=1
            n=-c
            a,b=[u for u in VARIABLES if u!=v]
            physical=[substitute(f,v,n,d) for f in [x,y,z,y-x,z-y,3*z*z-1,8*x-1]]+[d]
            if any(f==0 for f in physical):continue
            forbidden={g for f in physical for g,_ in sp.factor_list(f)[1]}
            opts=[]
            for eq in system:
                if eq==(aa,bb):continue
                fs=[substitute(f,v,n,d) for f in factors(*eq)]
                if 0 in fs:continue
                polys={g for f in fs for g,_ in sp.factor_list(f)[1]}
                opts.append(sorted((g for g in polys if g not in forbidden and not one_sign(g,(a,b))),key=str))
            opts.sort(key=len)
            assert opts
            for f in opts[0]:
                projected+=1
                r=sp.Poly(0,a,domain=sp.QQ)
                for candidates in opts[1:]:
                    if f in candidates:continue
                    g=sp.Poly(1,a,domain=sp.QQ)
                    for alternative in candidates:g*=resultant(f,alternative,b,a)
                    r=r.gcd(g)
                    if not possible(r,a):break
                if not possible(r,a):continue
                for count in counts:
                    angle_checks+=1
                    s=substitute(angle_sum(count),v,n,d)
                    assert not possible(r.gcd(resultant(f,s,b,a)),a),(system,count,f)
    print("words",len(words),"rank assignments",total,"unique systems",len(grouped))
    print("linear branches",linear,"projected factors",projected,"count-specific angle checks",angle_checks)
    print("remaining physical branches",0)
if __name__=="__main__":run()

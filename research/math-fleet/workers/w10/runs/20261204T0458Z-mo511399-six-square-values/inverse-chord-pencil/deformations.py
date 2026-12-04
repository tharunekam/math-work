"""All extensions by one positive integer of the five historical marks at fixed h."""
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json
from sympy import Matrix,Poly,Rational,Symbol,cancel,expand,factor,floor,ceiling,oo
from symbolic import forms,h

D=Path(__file__).resolve().parent
T=Symbol('t')
ANCHOR=Rational(779,46)
MARKS=(4,8,17,89,4870844)

def pencil_at(pairs,hh):
    S=[x+y for x,y in pairs];P=[x*y for x,y in pairs]
    H=Matrix([[p,s,1] for p,s in zip(P,S)])
    if H.det()==0:return None
    mu,nu,K=[cancel(w) for w in H.inv()*Matrix([(p-hh*s)**2 for p,s in zip(P,S)])]
    L=cancel(nu+hh*mu);M=cancel(K+mu**2/4)
    delta=cancel(nu**2+4*hh*hh*K)
    return {k:cancel(f/delta) for k,f in [('A',2*mu*nu-8*hh*K),('B',4*(M-hh*L)),('C',4*L),('k2',L**2)]}|{'det':factor(H.det()),'L':L,'delta':delta}
def integer_bands(N,D):
    # Ordered isolating intervals of width <=1/4 for every sign transition.
    T1=Poly(N-6*D,T);T2=Poly(D,T);E=(T1*T2).sqf_part()
    intervals=E.intervals(eps=Rational(1,4))
    high=max([1,*[int(ceiling(up))+1 for (_,up),_ in intervals]])
    assert (N/D).subs(T,high)<6 and T1.degree()>=0
    # Each gap between consecutive integers in this cut list lacks a boundary.
    cuts={1,high}
    for ((lo,up),_) in intervals:
        cuts.update(i for i in range(int(floor(lo))-1,int(ceiling(up))+2) if 1<=i<=high)
    cuts=sorted(cuts);bands=[]
    for i,left in enumerate(cuts):
        right=cuts[i+1]-1 if i+1<len(cuts) else left
        def valid(v):
            dv=D.subs(T,v)
            return dv!=0 and bool((N-6*D).subs(T,v)*dv>=0)
        if valid(left):bands.append([left,left])
        if right>left and valid(left+1):
            assert valid(right);bands.append([left+1,right])
    merged=[]
    for a,b in bands:
        if merged and merged[-1][1]+1==a:merged[-1][1]=b
        else:merged.append([a,b])
    return merged

def at_value(f,pairs,h0,t):
    ps=[tuple(int(T.subs(T,t)) if v==T else int(v) for v in pair) for pair in pairs]
    if len(set(tuple(sorted(pair))for pair in ps))<3 or any(x==y for x,y in ps):return dict(t=t,rejected='repeated pair or repeated within a pair')
    if f['det'].subs(T,t)==0:return dict(t=t,rejected='collinear (S,P) data')
    if f['delta'].subs(T,t)==0 or f['L'].subs(T,t)==0:return dict(t=t,rejected='singular normalization')
    A,B,C,k2=[cancel(f[n].subs(T,t))for n in ('A','B','C','k2')]
    x=Symbol('x')
    if any(not v.is_Integer for v in [A,B,C])or min(A-6,B-11,C-6)<0:return dict(t=t,rejected='coefficient integrality or minima')
    fac=Poly(x**3-A*x*x+B*x-C,x).ground_roots()
    co=sorted(int(u) for u in fac if u.is_Integer and u>0)
    if len(co)!=3 or k2<0 or isqrt(int(k2.p))**2!=k2.p or isqrt(int(k2.q))**2!=k2.q:return dict(t=t,rejected='split slopes or common ordinate not rational')
    marks=sorted(set(y for p in ps for y in p));vals=[prod(1+q*y for q in co)for y in marks]
    assert all(isqrt(y)**2==y for y in vals)
    return dict(t=t,slopes=co,marks=marks,ordinates=list(map(isqrt,vals)),k2=str(k2),six=len(marks)==6)
def run():
    rows=[]
    for fixed in MARKS:
        rest=[x for x in MARKS if x!=fixed]
        for i in range(1,4):
            first=(rest[0],rest[i]);second=tuple(x for x in rest if x not in first)
            pairs=(first,second,(fixed,T));F=pencil_at(pairs,ANCHOR);N,D=F['C'].as_numer_denom()
            if Poly(D,T).LC()<0:N,D=-N,-D
            bands=integer_bands(N,D)
            count=sum(b-a+1 for a,b in bands)
            print(pairs,count,bands[:15],flush=True)
            coeff=lambda p:list(map(int,Poly(p,T).all_coeffs()))
            nn,dd=coeff(N),coeff(D)
            def ev(coeffs,t):
                u=0
                for z in coeffs:u=u*t+z
                return u
            vals=[]
            if count<=3000000:
                for a,b in bands:
                    for t in range(a,b+1):
                        if ev(nn,t)%ev(dd,t)==0:vals.append(at_value(F,pairs,ANCHOR,t))
            else:print('pending',count,flush=True)
            row=dict(fixed_leftover=fixed,pairs=[list(first),list(second)],N=coeff(N),D=coeff(D),det=str(F['det']),positive_integer_C_ge6_bands=bands,band_size=count,all_integrality_tested=count<=3000000,integer_C=vals)
            if sorted([set(first),set(second)],key=lambda z:min(z))==[{4,17},{8,89}] and fixed==4870844:
                row['simple_positivity_checks']={}
                for sub in (16-T,18+T):
                    dd=coeff(D.subs(T,sub));nn=coeff((6*D-N).subs(T,sub))
                    assert min(dd+nn)>0
                    row['simple_positivity_checks'][str(sub)]={'D':dd,'6D_minus_N':nn}
            rows.append(row)
    control=forms([(8,89),(4,17),(17,4870844)])
    actual=[control[z].subs(h,ANCHOR)for z in ('A','B','C','k2')]
    assert actual==[332,15511,15180,Rational(165425225625,2116)]
    assert len(rows)==15
    out=dict(h=str(ANCHOR),fixed=MARKS,control_A_B_C_k2=list(map(str,actual)),cases=rows)
    (Path(__file__).resolve().parent/'deformations.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()

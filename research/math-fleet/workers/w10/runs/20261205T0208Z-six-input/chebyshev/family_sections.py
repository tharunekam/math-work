"""All candidate sections affine in T on the explicit varying family, plus exact controls."""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sympy as S
from rational_fibers import run

T,K=S.symbols('T K')
a,b,c=T-1,2*T-1,2*T**2-1
rat=S.Rational
proof=[]
square_sections=[]
for delta,branch in [(rat(1,2),'A'),(rat(1,3),'B'),(-1,'C')]:
    v=K+delta
    mark=K*T+v
    A,B,C=[1+coef*mark for coef in (a,b,c)]
    poly,allowed=(B,[0,1]) if branch=='A' else (A,[0,rat(1,2)])
    tests=[poly.subs(T,z) for z in allowed]+[S.discriminant(poly,T)]
    candidate_set=set()
    for test in tests:
        assert S.expand(test)!=0
        candidate_set.update(S.polys.polytools.ground_roots(test,K))
    candidate_set=sorted(k for k in candidate_set if k>0)
    checks=[]
    for k in candidate_set:
        y=S.cancel((A*B*C).subs(K,k)/(2*(T+1)))
        num,den=S.fraction(y)
        assert den.is_Integer
        lc,fac=S.factor_list(y,T)
        is_square=bool(lc>0 and S.integer_nthroot(lc.p,2)[1]
            and S.integer_nthroot(lc.q,2)[1] and all(e%2==0 for _,e in fac))
        checks.append({'slope':str(k),'section':str(mark.subs(K,k)),
                       'quotient_factorization':str(S.factor(y)), 'square':is_square})
        if is_square:
            square_sections.append(str(mark.subs(K,k)))
    proof.append({'branch':branch,'delta':str(delta),'necessary_polynomials':[str(S.factor(p)) for p in tests],'candidates':checks})
assert square_sections==['2*T + 1']
# Positive constant w: F(T,w) degree four; roots of A,B differ unless w=1,
# while C can include either only at T=0,1/2,1, matching possible crossing values.
w=S.symbols('w')
Ac,Bc,Cc=[1+coef*w for coef in (a,b,c)]
ia=(w-1)/w
assert S.cancel(Cc.subs(T,ia)-(w-1)*(w-2)/w)==0
constant_cases=[]
for val in (1,2):
    valF=S.factor((Ac*Bc*Cc).subs(w,val))
    lead,fs=S.factor_list(valF,T)
    good=bool(S.integer_nthroot(lead,2)[1] and all(e%2==0 for _,e in fs))
    constant_cases.append({'w':val,'F':str(valF),'square':good})
assert [e['w'] for e in constant_cases if e['square']]==[1]

# Independent exhaustive direct evaluation in a small common box.
brute=[]
for aa in range(1,7):
    for bb in range(aa+1,150):
        for cc in range(bb+1,151):
            for x in range(1,8):
                F=lambda h:(1+aa*h)*(1+bb*h)*(1+cc*h)
                rr=Fraction(cc*x+1,bb*x+1)
                if rr.numerator>80 or isqrt(F(x))**2!=F(x):continue
                mark=(4*(bb-aa)*rr*(rr-1)-aa)/(aa*bb)
                if mark.denominator==1 and mark>0 and mark!=x and isqrt(F(int(mark)))**2==F(int(mark)):
                    brute.append((aa,bb,cc,x,int(mark)))
rows=run(6,7,80)['hits']
inv=[(q['a'],q['b'],q['c'],q['x'],q['X']) for q in rows if q['c']<=150]
assert sorted(brute)==sorted(inv) and len(brute)==2
# A direct small search for a third integer on first 149 family members.
extra=[]
for s in range(2,151):
    t=2*s*s-1
    aa,bb,cc=t-1,2*t-1,2*t*t-1
    for x in range(2,25001):
        if x==2*t+1:continue
        v=(1+aa*x)*(1+bb*x)*(1+cc*x)
        if isqrt(v)**2==v:extra.append([s,aa,bb,cc,x,isqrt(v)])
print(json.dumps(dict(affine_branches=proof, affine_sections=square_sections,
                      constant_cases=constant_cases,small_rational_inverse_direct_hits=brute,
                      third_mark_finite_box={'s':[2,150],'x':[2,25000],'extra':extra}),
                 indent=2))

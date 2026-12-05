"""Exact classification of marks quadratic in T on the positive two-mark family."""
import json
import sympy as S
T,V=S.symbols('T V')
forms=[(f'constant1 linear{u}',V*T**2+u*T+1) for u in [0,1,2]]
forms.append(('other constant',V*T**2+(-6-3*V/2)*T+5+V/2))
out=[]
for name,N in forms:
    FF=(1+(T-1)*N)*(1+(2*T-1)*N)*(1+(2*T**2-1)*N)
    const,parts=S.factor_list(FF)
    fac=[f for f,e in parts if e%2 and S.degree(f,T)>0]
    constparts=[f for f,e in parts if S.degree(f,T)==0]
    assert fac
    tests=constparts[:]
    for i,f in enumerate(fac):
        tests.append(S.LC(S.Poly(f,T)))
        tests.append(S.discriminant(f,T))
        tests.extend(S.resultant(f,g,T) for g in fac[:i])
    cand=set()
    critical=set()
    for test in tests:
        assert test!=0
        if S.degree(test,V)>0:
            critical.update(str(p) for p,e in S.factor_list(test)[1])
            cand.update(S.polys.polytools.ground_roots(test,V))
    checks=[]
    for k in sorted(k for k in cand if k>0):
        ff=S.factor(FF.subs(V,k))
        lc,facv=S.factor_list(ff,T)
        good=bool(lc>0 and S.integer_nthroot(lc.p,2)[1] and S.integer_nthroot(lc.q,2)[1] and all(e%2==0 for _,e in facv))
        checks.append(dict(v=str(k),N=str(N.subs(V,k)),F=str(ff),square=good))
    out.append(dict(case=name,N=str(N),odd_factors=list(map(str,fac)),critical_factors=sorted(critical),candidate_checks=checks))
print(json.dumps(out,indent=2))

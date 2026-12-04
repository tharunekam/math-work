"""Exact necessary spokes for off-circle sites near an eight-point circular progression.
All seven chord lengths of steps 1..7 occur.  A coincident pair of spokes puts
q=r exp(i e θ/2), where e=1..7 up to reversing the progression, r real signed.
Use T=2cos(θ/2) with integral Chebyshev traces C_k(T)=2cos(kθ/2).
"""
from itertools import permutations
from collections import Counter
import json
import sympy as s


def run():
    t=s.symbols('T');poly=lambda f:s.Poly(f,t,domain=s.QQ);C=[poly(2),poly(t)]
    for j in range(2,31):C.append(poly(t)*C[-1]-C[-2])
    D=[poly(2)-C[2*k] for k in range(1,8)]
    low=poly(1)
    for n in range(1,16):low=s.lcm(low,C[2*n]-poly(2)).sqf_part()
    counts=Counter();remaining=[]
    def trim(g,H):return g.exquo(g.gcd(H))
    for e in range(1,8):
        arcs=sorted({abs(2*j-e) for j in range(8)});P=[C[k] for k in arcs];a,b=P[:2];v=a-b
        for i,j in permutations(range(7),2):
            counts['axis_and_two_distinct_hits']+=1
            u=D[j]-D[i];F=u*u-a*u*v+(poly(1)-D[i])*v*v
            assert not F.is_zero
            g=F.sqf_part()
            g=trim(trim(trim(trim(g,low),u-v),u+v),v)
            for c in P[2:]:
                if g.degree()==0:break
                cov=poly(1)
                for d in D:
                    L=u*(a-c)+(D[i]-d)*v
                    cov=s.lcm(cov,g.gcd(L))
                g=cov.monic()
            if g.degree()>0:
                remaining.append({'axis_sum':e,'old_steps':[i+1,j+1],'phase_factor':str(g.factor_list())})
            else:counts['no_nonunit_offcircle_phase']+=1
    return {'counts':dict(counts),'remaining':remaining}


if __name__=='__main__':print(json.dumps(run(),indent=2))

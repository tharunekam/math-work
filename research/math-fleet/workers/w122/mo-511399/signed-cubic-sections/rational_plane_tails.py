"""Classify simultaneous vanishing of the first two tail coefficients in the rational plane."""
import json
import sympy as sp

w,r,L,i = sp.symbols('w r L i')
g1 = -r**3/6
g2 = 3*r**5/40-r**3/72
g3 = -5*r**7/112+r**5/240-5*r**3/864
G = r+w*g1+w**2*g2+w**3*g3
sq = sp.Integer(1)
first = [sp.expand(G.subs(r,sq)).coeff(w,j) for j in range(4)]
second = sp.series(G.subs(r,1/sp.sqrt(4+w)),w,0,4).removeO().expand()
j = 2*(L-i)
H = [i*first[k]+j*second.coeff(w,k) for k in range(4)]
assert sp.simplify(H[0]-L) == 0


def eval_r(p):
    return p.subs(r,L)


r1 = sp.factor(H[1]-eval_r(g1))
r2 = sp.factor(H[2]-eval_r(g1.diff(r))*r1-eval_r(g2))
r3 = sp.factor(H[3]-eval_r(g1.diff(r))*r2-eval_r(g1.diff(r,2))*r1**2/2
               -eval_r(g2.diff(r))*r1-eval_r(g3))
D1 = sp.factor(3*r1**2/L**4-2*r2/L**3)
D2 = sp.factor(-4*r1**3/L**5+6*r1*r2/L**4-2*r3/L**3)
solution = sp.solve(sp.together(D1).as_numer_denom()[0],i)
assert len(solution)==1
i_of_L = solution[0]
residual = sp.factor(D2.subs(i,i_of_L))
numer = sp.together(residual).as_numer_denom()[0]
roots = sp.polys.polytools.ground_roots(numer,L)
rows = []
for root in roots:
    if root != 0:
        i0 = sp.simplify(i_of_L.subs(L,root)); j0=2*(root-i0)
        if i0.is_integer and j0.is_integer:
            rows.append([int(i0),int(j0)])
assert sorted(rows)==[[-1,0],[0,-1],[0,1],[1,0]]
print(json.dumps(dict(D1=str(D1),D2=str(D2),i_when_first_tail_vanishes=str(i_of_L),
                      second_after_substitution=str(residual),integral_pairs=sorted(rows)),indent=2))

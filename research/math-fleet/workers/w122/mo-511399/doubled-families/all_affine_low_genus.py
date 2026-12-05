"""Certify every positive rational slope and rational intercept giving a genus-zero/one cover."""
from itertools import combinations
from math import prod
from pathlib import Path
import json
import sympy as S
t,a,z=S.symbols('t a z')
def rational_roots(F,var):
    if F==0:raise ValueError('zero elimination polynomial')
    return [r for r in S.Poly(F,var).ground_roots()]

def main(m):
    W=U=S.Integer(1)
    for i in range(m):
        W,U=S.expand((2*t+1)*W+2*(t+1)*U),S.expand(2*t*W+(2*t+1)*U)
    x=a*t+z;A=1+x;B=1+4*(t+1)*x;C=1+W**2*x
    candidates=[S.discriminant(B,t),S.discriminant(C,t),S.resultant(A,B,t),S.resultant(A,C,t),S.resultant(B,C,t)]
    components=[]
    for poly in candidates:
        for h,_ in S.factor_list(poly)[1]:
            if h.has(z) and h not in components:components.append(h)
    print('m',m,'component degrees',[(S.degree(h,a),S.degree(h,z)) for h in components],flush=True)
    restrictions=[]
    def keep(label,poly):
        vals=sorted(r for r in rational_roots(poly,a) if r>0)
        if vals:restrictions.append([label,list(map(str,vals))])
        return set(vals)
    slopes=set()
    for i,h in enumerate(components):
        slopes|=keep(['lc',i],S.LC(S.Poly(h,z)))
        slopes|=keep(['disc',i],S.discriminant(h,z))
    for (i,h),(j,g) in combinations(enumerate(components),2):
        r=S.resultant(h,g,z)
        slopes|=keep(['intersection',i,j],r)
    print('m',m,'slopes',len(slopes),flush=True)
    result=[];checked=0
    for p in sorted(slopes):
        specs=[h.subs(a,p) for h in components]
        # Also check simple roots on a slope where some other component degenerates.
        intercepts={q for h in specs for q in rational_roots(h,z)}
        for q in sorted(intercepts):
            value=(A*B*C).subs({a:p,z:q});fac,fs=S.factor_list(value)
            rad=S.expand(prod(f for f,k in fs if k%2))
            checked+=1
            if S.degree(rad,t)<=4:
                result.append([str(p),str(q),str(S.factor(fac*rad)),int(S.degree(rad,t))])
    print('m',m,'tested',checked,'curves',result,flush=True)
    return dict(m=m,W=str(W),components=list(map(str,components)),restrictions=restrictions,slopes=len(slopes),checked=checked,results=result)
if __name__=='__main__':
    for m in [2,3]:
        out=main(m);Path(f'all-affine-low-genus-{m}.json').write_text(json.dumps(out,indent=2)+'\n')

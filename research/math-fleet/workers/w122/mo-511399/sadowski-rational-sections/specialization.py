import sympy as S
from itertools import combinations
from math import isqrt,prod
import sys,json
from pathlib import Path
from local_rank import bound_roots
t=S.symbols('t');b=12*t+7;c=12*t*t+19*t+8
twist='--twist' in sys.argv
disc=33*t*t+46*t+17 if twist else 1
e=[-disc*b,-disc*c,-disc*b*c];rows=[]
for root in e:
    a,fs=S.factor_list(prod(root-z for z in e if z!=root))
    content=[p for p in S.factorint(abs(a))]
    factors=[s for s,k in fs]
    rows.append((content,[S.lambdify(t,p,'math') for p in factors]))
def inject(v):
    cert=[]
    for const,func in rows:
        vals=[f(v) for f in func]
        full=[]
        for m in range(1,1<<len(vals)):
            x=abs(prod(a for i,a in enumerate(vals) if m>>i&1))
            for n in range(1<<len(const)):
                y=x*prod(a for i,a in enumerate(const) if n>>i&1)
                if isqrt(y)**2==y:return None
                full.append(y)
        cert.append(full)
    return cert
for n in range(1,2001):
    cert=inject(n)
    if cert is None:continue
    abc=(1,12*n+7,12*n*n+19*n+8)
    roots=tuple(int(p.subs(t,n)) for p in e)
    r=bound_roots(roots,10000);print(n,r['upper'],flush=True)
    if r['upper']==(1 if twist else 2):
        j=dict(t=n,curve=abc,twist=int(S.sympify(disc).subs(t,n)),injectivity_squarefree_tests=cert,rank_bound=r)
        print(json.dumps(j),file=open(Path(__file__).parent/('twist-specialization.json' if twist else 'specialization.json'),'w'));break

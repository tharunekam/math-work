"""Parametrize each conic having a known rational point, giving a binary quartic cover."""
from itertools import permutations
from functools import reduce
from math import gcd,isqrt,prod
from pathlib import Path
import json
from sympy import factorint,symbols
from sympy.solvers.diophantine.diophantine import diop_ternary_quadratic
x,y,z=symbols('x y z',integer=True)

def conic(A,B,C):
    coeff=[A,B,C];sy=[x,y,z]
    for perm in permutations(range(3)):
        sol=diop_ternary_quadratic(sum(coeff[k]*t*t for k,t in zip(perm,sy)))
        if sol is None or any(h is None for h in sol):continue
        P=[0]*3
        for i,v in zip(perm,sol):P[i]=int(v)
        if any(P) and sum(h*s*s for h,s in zip(coeff,P))==0:
            g=gcd(*P);return [r//g for r in P]
    return None

def sq(a):
    x,y,z=a
    return [x*x,2*x*y,y*y+2*x*z,2*y*z,z*z]

def main():
    unresolved={(1,5544,1330561),(1,22861,38406481)};qforms=[]
    rows=json.load(open('selmer-cover-cases.json'))
    for abc,cos,d in rows:
        if tuple(abc) not in unresolved:continue
        a,b,c=abc;e=(-a*b,-a*c,-b*c)
        for i in range(3):
            j=(i+1)%3;k=(i+2)%3;co=[e[j]-e[k],d[j],-d[k]]
            P=conic(*co)
            if P is None:continue
            # Each nonzero pivot gives a different projective-height parametrization.
            for v in range(3):
                if not P[v]:continue
                m=(v+1)%3;n=(v+2)%3;forms=[[p*co[m],0,p*co[n]] for p in P]
                forms[m][0]-=2*co[m]*P[m];forms[m][1]-=2*co[n]*P[n]
                forms[n][1]-=2*co[m]*P[m];forms[n][2]-=2*co[n]*P[n]
                h=gcd(*(z for f in forms for z in f));forms=[[z//h for z in f] for f in forms]
                T,V,W=forms;u=[d[i]*(d[j]*B+(e[j]-e[i])*A) for A,B in zip(sq(T),sq(V))]
                g=gcd(*u);fac=factorint(g);v0=prod(p**(k//2) for p,k in fac.items())
                f=[h//(v0*v0) for h in u]
                qforms.append(dict(abc=abc,d=d,omitted=i,conic=P,chart=v,forms=forms,quartic=f,scale=int(v0)))
    Path('residual-quartics.json').write_text(json.dumps(qforms,separators=(',',':'))+'\n')
    with open('residual-quartics.txt','w') as o:
        for i,f in enumerate(qforms):print(i,*f['quartic'],file=o)
    print('quartic charts',len(qforms))
if __name__=='__main__':main()

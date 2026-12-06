from sympy import symbols, cancel,factor,Poly,gcd,degree
t=symbols('t')
a=(t*t+2*t-1)/(1+t*t)
c=(-t*t+2*t+1)/(1+t*t)
u=cancel(a*c);v=cancel((c*c-a*a)/2)
N=t**4-6*t*t+1;D=(1+t*t)**2
L=cancel(4*(4*u*u-1)/u);A=cancel((4*u*u+1)**2/u**2);B=cancel(L*L*v*v)
marks=[a,-a,1,-1,c,-c,1/(4*u)]
S=(N*D)**2
Z=[]
for z in marks:
 X=cancel(L*(z-u));v=cancel(S*(A+X+B/X));Z.append(v)

from sympy import factor_list
E=(4*N*N+D*D)**2-32*N*(4*N*N-D*D)*t*(1-t*t)
F=(4*N*N+D*D)**2+32*N*(4*N*N-D*D)*t*(1-t*t)
from itertools import combinations
G=[]
for i,z in enumerate(Z):
 for j,(e,g,k) in enumerate([(0,E,F),(E,0,F),(F,0,E)]):
  N0,D0=cancel(e+(e-g)*(e-k)/(z-e)).as_numer_denom()
  G.append((i,j,Poly(N0,t),Poly(D0,t)))
from itertools import combinations
from collections import Counter
degrees=Counter()
for i,j,a,b in G:
    assert a.degree()==b.degree()+16 and b.degree() in (4,16)
    assert gcd(a,b).degree()==0
for (i,j,a,b),(k,l,c,d) in combinations(G,2):
    if i==k or gcd(b,d).degree()==0:continue
    g=gcd(a,c)
    degrees[g.degree()]+=1
    if g.degree()==16:
        assert (i==6 and j==0) or (k==6 and l==0)
        assert any(g.monic()==Poly(root,t).monic() for root in [E,F])
assert degrees==Counter({0:4,4:2,16:4})
print('Verified 21 translated section coordinates and the ten possible common-pole pairs:',degrees)

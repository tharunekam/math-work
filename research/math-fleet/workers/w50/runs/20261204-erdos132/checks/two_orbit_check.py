"""Exact finite corroboration; not a proof of the unrestricted conjecture."""
from itertools import product, combinations
import json
P=list(product(range(3),repeat=2))
forms=[]
for a,b,c in product(range(3),repeat=3):
    def q(x,y): return (a*x*x+b*x*y+c*y*y)%3
    d=[[q(x-u,y-v) for u,v in P] for x,y in P]
    best,supports,weighted=0,0,0
    for mask in range(1,1<<len(P)):
        I=[i for i in range(len(P)) if mask>>i&1]
        if any(d[i][j]==2 for i,j in combinations(I,2)): continue
        if any(all(d[i][j]==1 for i,j in combinations(J,2)) for J in combinations(I,4)): continue
        zeros=[J for k in range(1,len(I)+1) for J in combinations(I,k)
               if all(d[i][j]==0 for i,j in combinations(J,2))]
        if any(len(J)>3 for J in zeros): continue
        supports+=1
        for w in product(range(1,4),repeat=len(I)):
            weighted+=1
            W=dict(zip(I,w))
            if all(sum(W[i] for i in J)<=3 for J in zeros):
                best=max(best,sum(w))
    assert best<=9,(a,b,c,best)
    forms.append(dict(form=[a,b,c],max_sites=best,supports=supports,weighted=weighted))
# Symbolic identity over Z, hence valid over every commutative ring.
import sympy as sp
x,y,s,t,A,B,C,u,v=sp.symbols('x y s t A B C u v')
Q=lambda x,y:A*x*x+B*x*y+C*y*y
L=-(2*A*s+B*t)*x-(B*s+2*C*t)*y
p=Q(x,y); k=Q(s,t)
actual=(Q(x-s,y-t)-u)*(Q(x-s,y-t)-v)
span=p*p+2*p*L+(2*k-u-v)*p+L*L+(2*k-u-v)*L+(k-u)*(k-v)
assert sp.expand(actual-span)==0
def gram(a,b,c,d,e,f):
    x,y,z=a+b-d,a+c-e,b+c-f
    return 8*a*b*c+2*x*y*z-2*a*z*z-2*b*y*y-2*c*x*x
for exps in product(range(3),repeat=6):
    assert gram(*[4**k for k in exps])%3==1
print(json.dumps(dict(forms=len(forms),maximum=max(f['max_sites'] for f in forms),
    supports=sum(f['supports'] for f in forms),weighted=sum(f['weighted'] for f in forms),
    gram_exponent_tuples=3**6,applicable_color_patterns=64*3**6,
    polynomial_span_identity=True,details=forms),indent=2))

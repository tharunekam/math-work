import sympy as sp
import json
x=sp.symbols('x')
def P(v):return sp.Poly(v,x,domain=sp.ZZ)
D,c0,c1,c2=map(P,[x**3+x**2+x+1,x**3,x**2*(x+1),x*(x*x+x+1)])
v=[P(1),P(0),P(0)]; powers={0:v}
for i in range(1,24):
 v=[-c0*v[2],D*v[0]-c1*v[2],D*v[1]-c2*v[2]]
 powers[i]=[v[0]-D**i,v[1],v[2]]
def remove(w):
 for f in [P(x),P(x+1),P(x*x+1)]:
  while w and w.rem(f).is_zero:w=w.exquo(f)
 return w
def obs(n):
 a,b=powers[4],powers[n]
 return [remove(a[i]*b[j]-a[j]*b[i]) for i,j in [(0,1),(0,2),(1,2)]]
import math, hashlib
from functools import reduce
from pathlib import Path

ps=[7,13,102543251,518296420223235061]
minors=obs(23)
a,b,g=sp.gcdex(minors[0].to_field(),minors[2].to_field())
assert g.as_expr()==1
h=reduce(math.lcm,(int(c.q) for m in [a,b] for c in m.all_coeffs()),1)
left,right=[(z*h).set_domain(sp.ZZ) for z in [a,b]]
assert h==math.prod(ps) and left*minors[0]+right*minors[2]==P(h)
def ascending(a):return [str(c) for c in reversed(a.all_coeffs())]
ladder={}
def prove_prime(n):
 if n==2 or str(n) in ladder:return
 factors=sp.factorint(n-1)
 for q in factors:prove_prime(int(q))
 w=next(w for w in range(2,1000) if pow(w,n-1,n)==1 and all(pow(w,(n-1)//int(q),n)!=1 for q in factors))
 ladder[str(n)]={'witness':str(w),'factors':[[str(q),int(e)] for q,e in sorted(factors.items())]}
for p in ps:prove_prime(p)
cases=[]
for p in ps:
 mm=[sp.Poly(z.as_expr(),x,modulus=p) for z in minors]
 gg=mm[0].gcd(mm[1]).gcd(mm[2])
 fs=sp.factor_list(gg)[1]
 assert all(e==1 for _,e in fs)
 cases.append({'p':str(p),'factors':[[str(int(y)%p) for y in reversed(f.all_coeffs())] for f,_ in fs]})
bundle={'exponents':[0,4,5,23],'minors_zero_based':[0,2],'resultant_multiple':str(h),'bezout':[ascending(left),ascending(right)],'primes':ladder,'residue_cases':cases}
out=json.dumps(bundle,indent=2)+'\n';Path('bose-four-point-certificate.json').write_text(out)
print('bytes',len(out),'sha256',hashlib.sha256(out.encode()).hexdigest(),'Bezout degrees',[left.degree(),right.degree()],'prime certificates',len(ladder))

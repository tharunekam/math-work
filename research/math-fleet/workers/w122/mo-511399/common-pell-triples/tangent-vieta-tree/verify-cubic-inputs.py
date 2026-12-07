import sympy as S
from itertools import combinations,product
from functools import lru_cache
u,a,b=S.symbols('u a b')
def radical(f):
 f=S.Poly(f,a,b,domain=S.QQ)
 return S.prod(q.as_expr() for q,e in f.factor_list()[1])
@lru_cache(maxsize=None)
def eliminate(g,h):return S.factor(S.resultant(g,h,b))
def check(mode,X,forms,limit=3):
 forms=[radical(q) for q in forms]
 ans=set()
 for ids in combinations(range(len(forms)),limit):
  fs=[forms[j] for j in ids]
  first=eliminate(fs[0],fs[1]);second=eliminate(fs[0],fs[2]);third=eliminate(fs[1],fs[2])
  d=S.gcd(first,S.gcd(second,third))
  if not d:
   raise AssertionError(('left parameter free',mode,ids))
  for aa in S.polys.polytools.ground_roots(d,a):
   vals=[v.subs(a,aa) for v in fs];p=S.gcd(vals[0],S.gcd(vals[1],vals[2]))
   if not p:
    raise AssertionError(('right parameter free',mode,ids,aa))
   for bb in S.polys.polytools.ground_roots(p,b):
    if (aa,bb) in ans:continue
    x=S.Poly(X.subs({a:aa,b:bb}),u)
    if x.degree()!=3 or x.LC()<=0:continue
    ans.add((aa,bb));x=x.as_expr();A=1+x;B=1+(u+1)*x;C=1+u*u*x
    ker=S.prod(f for f,n in S.factor_list(A*B*C)[1] if n%2)
    assert S.degree(ker,u)>2,(mode,aa,bb,x,ker)
 assert not ans,(mode,ans)
 print(mode,'verified all necessary resultant triples',flush=True)
 return ans
def ds(X):
 A=1+X;B=1+(u+1)*X;C=1+u**2*X
 return A,B,C
t=u+1
X=(2*a+(a*a+2*b)*t+2*a*b*t*t+b*b*t**3).expand();A,B,C=ds(X)
check('Bmax',X,[S.discriminant(A,u),S.discriminant(C,u),A.subs(u,-1),A.subs(u,1)])
X=S.cancel(((1-2*a*u)*(1+a*u+b*u*u)**2-1)/u**2);A,B,C=ds(X)
check('Cmax',X,[S.discriminant(A,u),S.discriminant(B,u),A.subs(u,0),2*a+1])
f=S.Poly(B.subs(u,u-1),u);l=f.nth(1)/2;k=(f.nth(2)-l*l)/2
for j,extra in enumerate([S.discriminant(A,u),2*a+1]):
 check('bothmax'+str(j),X,[f.nth(3)-2*l*k,f.nth(4)-k*k,extra])
for x1,x2 in combinations([-1,0,1],2):
 x3=next(t for t in [-1,0,1] if t not in (x1,x2))
 X=(u-x1)*(u-x2)*(a*u+b)-1;A,B,C=ds(X)
 check('neither'+str((x1,x2)),X,[S.discriminant(A,u),S.discriminant(B,u),S.discriminant(C,u),A.subs(u,x3)])

D=u*u-u-1;T=a*u+b;X=T*D+u-2
A=X+1;B=(u+1)*T+1;C=u*u*T+u-1
fs=[b+1,b+a,b-a-2,S.discriminant(A,u),S.discriminant(B,u),S.discriminant(C,u)]

common=[]
for ids in combinations(range(6),3):
 gb=S.groebner([fs[i] for i in ids],[b,a],order='lex')
 pols=[q.as_expr() for q in gb.polys]
 if pols==[1]:continue
 univ=S.gcd_list([q for q in pols if not q.has(b)])
 assert univ!=0
 for aa in S.polys.polytools.ground_roots(univ,a):
  if aa<=0:continue
  part=S.gcd_list([q.subs(a,aa) for q in pols])
  assert part!=0
  for bb in S.polys.polytools.ground_roots(part,b):common.append((aa,bb))
assert set(common)=={(1,-1)},common
xp=X.subs({a:1,b:-1});Ap=1+xp;Bp=1+(u+1)*xp;Cp=1+u*u*xp
kernel=S.prod(f for f,e in S.factor_list(Ap*Bp*Cp)[1] if e%2)
assert S.degree(kernel,u)==4
print('Common-factor case verified.')

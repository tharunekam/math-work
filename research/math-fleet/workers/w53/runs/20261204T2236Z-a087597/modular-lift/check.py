import itertools, json, math, hashlib, pathlib, sys
sys.set_int_max_str_digits(0)
def tri(n): return n*(n+1)//2
def diff(m):
 d=list(map(int,str(m))); return int('0'+''.join(str(abs(a-b)) for a,b in zip(d,d[1:])))
def identity(E):
 X=[10**e for e in E];U=sum(X);V=sum(x*x for x in X);m=tri(18*(1+U));v=diff(m);assert 10*v==1660+3003*U+1562*U**2-20*V-1000*X[-1]**2
 assert 5*(8*v+1)==6645+12012*U+6248*U**2-80*V-4000*X[-1]**2 and len(str(v))==len(str(m))-1 and str(v)[0]=='5';return v
checks=0
for t in range(1,6):
 for C in itertools.combinations(range(1,12),t):
  S=[0]+list(C)+[a+b for i,a in enumerate(C) for b in C[i:]]
  if len(set(S))!=len(S):continue
  for gap in (4,7): identity([gap*c for c in C]);checks+=1
for q in (1,3):
 for N in (4,6):
  d=identity([N*3**j for j in range(q)])
  for M in range(1,151):
   v=M
   while v%2==0:v//=2
   while v%5==0:v//=5
   if v!=q or 10**(N-1)%(M//q):continue
   assert any(tri(i)%M==d%M for i in range(2*M))
more=0
for M in range(1,2001):
 q=M
 while not q%2:q//=2
 while not q%5:q//=5
 h=M//q
 # Congruence from the exact construction, evaluated without enormous decimal strings.
 d=(66 if q==1 else 66%q)+q*((166-(66 if q==1 else 66%q))*pow(q,-1,h)%h) if h>1 else 66%q
 assert any((tri(i)-d)%M==0 for i in range(2*M));more+=1
print(json.dumps(dict(scope='finite replay of identities and modular obligations only',identity_inputs=checks,moduli=more,exact_sample_N4=identity([4]),program_sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()),indent=2))

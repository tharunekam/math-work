import math,itertools,json
W=360360; Q=(17,19,31); M=W*math.prod(Q); P=math.lcm(M,720)
assert P==2*M
# q7 elevated ell and fully exhausted fixed forms; q7 1430 is impossible
patterns=[(7,330,False),(7,110,True),(11,210,False),(11,390,False),(11,546,False)]
def tau(x):
 t=1;p=2
 while p*p<=x:
  e=0
  while x%p==0:x//=p;e+=1
  t*=e+1;p+=1
 return t*(2 if x>1 else 1)
T=2*tau(M)-3
# CRT endpoint cells; all possible divisors of M have small prime powers.
mods=(W,*Q); weights=[M//m*pow(M//m,-1,m) for m in mods]
def fail(rs):
 n=sum(a*w for a,w in zip((0,*rs),weights))%M
 for j in range(1,T+1):
  d=math.gcd(n-j,M);lo=2*taus[d]
  if lo>j+2:return (j,d,lo)
 return None
taus={math.prod(p**e for p,e in zip((2,3,5,7,11,13,*Q),es)):math.prod(e+1 for e in es) for es in itertools.product(range(4),range(3),*([range(2)]*7))}
F={rs:fail(rs) for rs in itertools.product(*(range(p) for p in Q))}
units=[a for a in range(W) if math.gcd(a,W)==1]
def base(a,q,C,elev,m):
 # for every prime power m used, 720 divisible by unit-group orders. For nonunits actual exponents >=16.
 return C*(pow(a,720+(a+1)%720,m) if elev else a)%m
# W and Q have distinct primes, so reduce exponent only by periods that are divisors of 720.
def residue(a,q,C,elev,m):return (q*pow(base(a,q,C,elev,m),720+(a-1)%720,m)+2*pow(a,5,m)-2)%m
# for a mod W, 720 is not a divisor of W, but W multiple of all wheel unit-group orders.
def general(a,q):
 if a%4!=1 or pow(a,5,11)!=1:return False
 if q==7:
  return a%5==1 and a%7==1 and ((a%9==1 and a%13==10) or (a%9 in (2,5,8) and a%13 in (4,6,10)))
 return a%9==1 and a%5 in (1,3) and a%7 in (1,6) and a%13 in (1,6) and sum(a%p==1 for p in (5,7,13))<=2
A={q:[a for a in units if general(a,q)] for q in (7,11)}
# Independent local consistency table in mod9; C here is B/ell.
mod9=[[a,[c for c in (1,2,4,5,7,8) if (7*pow(c*a,4,9)+2*pow(a,5,9)-2)%9==0]] for a in (2,5,8)]
assert all(c==[2,7] for a,c in mod9)
assert not any(residue(a,7,1430,False,W)==0 for a in units)
out={'W':W,'M':M,'period':P,'cutoff':T,'general':{str(q):len(a) for q,a in A.items()},'mod9':mod9,'patterns':[]}
for q,C,elev in patterns:
 wheel=[a for a in units if residue(a,q,C,elev,W)==0]
 assert all(a in A[q] for a in wheel)
 if q==7: assert len(wheel)==10
 else: assert len(wheel)==10
 total=0;passed=0;cells=set();surv=set();hist={};excluded_ell=[]
 for a0 in wheel:
  ct=0
  for a in (a0,a0+W):
   vals=[[ (q*pow(C*(pow(b,720+(a+1)%720,p) if elev else b),720+(a-1)%720,p)+2*pow(b,5,p)-2)%p for b in range(1,p)] for p in Q]
   for rs in itertools.product(*vals):
    total+=1;cells.add(rs); f=F[rs]
    if f is None:passed+=1;ct+=1;surv.add(rs)
    else:hist[str(f[0])]=hist.get(str(f[0]),0)+1
  if ct==0:excluded_ell.append(a0)
 exceptions=[l for l in Q if residue(l,q,C,elev,W)==0 and l>13]
 out['patterns'].append({'q':q,'C':C,'elev':elev,'wheel':len(wheel),'classes':total,'pass':passed,'cells':len(cells),'surviving_cells':len(surv),'excluded_wheel_classes':excluded_ell,'ell_exceptions':exceptions,'hist':hist,'surviving_mod17':sorted({x[0] for x in surv})})
print(json.dumps(out,sort_keys=True,separators=(',',':')))

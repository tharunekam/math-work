import json, math
J=1069
LIM=4*J+1
W=360360
C=json.load(open('residues.json'))
primes=[p for p in range(2,LIM+1) if all(p%d for d in range(2,math.isqrt(p)+1))]
assert len(primes)==587

def exp(l): return 14 if l==2 else 8 if l==3 else 5 if l in (5,7,11,13) else 3 if l<37 else 2

def endpoint(x): return 452*(504*x*x+1)**2+52

def val(z,l,e):
 a=0
 while a<e and z%l==0:a+=1;z//=l
 return a

def check(b):
 it=iter(C[str(b)]); rows=[]
 for l in primes:
  q=l**exp(l)
  if l<=J:x=next(it)
  else:x=next(x for x in range(1,l) if (504*x*x+1)%l and (252*x*x+1)%l and (endpoint(x)%l==0 or endpoint(x)%l>J))
  assert 0<x<q and x%l and (252*x*x+1)%l
  y=504*x*x+1
  assert (y%13==0 and y%169!=0) if l==13 else y%l!=0
  assert endpoint(x)%math.gcd(q,W)==0
  if l==17: assert endpoint(x)%17==b
  rows.append((l,q,x))
 assert next(it,None) is None
 target=1080 if b==13 else 1440
 t=[1]*(J+1); D=1; factors=[]
 for l,q,x in rows:
  e=exp(l); n=endpoint(x)%q
  for j in range(1,J+1):
   a=val((n-j)%q,l,e); assert a<e
   if j==52:assert a=={2:2,13:2,113:1}.get(l,0)
   if j==504:assert a=={2:6,3:2,7:1,113:1}.get(l,0)
   t[j]*=a+1
  a=val((n-target)%q,l,e)
  if a:D*=l**a;factors.append([l,a])
 # fixed factor counts including two separate factors at j165 and 1069; j52 and 504 have squared residuals
 counts=[t[j]*(3 if j==52 else 6 if j==504 else 4 if j in (165,1069) else 2) for j in range(1,J+1)]
 assert counts[51]==54 and counts[503]==504
 assert all(c<=j+(1 if j>52 else 2) for j,c in enumerate(counts,1))
 tau=math.prod(a+1 for l,a in factors)
 assert 2*tau>target+2
 # threshold for pairing: monotone polynomial, exact binary search
 lo,hi=0,D
 while hi-lo>1:
  m=(lo+hi)//2
  if endpoint(m)-target>D*D:hi=m
  else:lo=m
 assert endpoint(hi)-target>D*D and endpoint(hi-1)-target<=D*D
 return {'branch':b,'checks':len(rows)*J,'minimum_earlier_slack':min(j+1-counts[j-1] for j in range(53,J+1)),'selected_counts':[counts[j-1] for j in (52,165,504,1069)],'target':target,'factors':factors,'D':str(D),'tau_D':tau,'threshold':hi}
print(json.dumps([check(b) for b in (13,15)],separators=(',',':')))

import json, math
from pathlib import Path
J=1440
LIM=4*J+1
EXTRA={9209:5372,9221:3842,9227:769,9239:8469}
PROFILE={int(k):v for k,v in json.loads(Path('profile.json').read_text()).items()}
def prime(p):return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
def N(x):return 452*(504*x*x+1)**2+52
def exp(l):return 14 if l==2 else 8 if l==3 else 5 if l in (5,7,11,13) else 3 if l<=LIM else 2
def valid(l,x):
 y=504*x*x+1
 return x%l!=0 and (252*x*x+1)%l!=0 and (y%13==0 and y%169!=0 if l==13 else y%l!=0) and N(x)%math.gcd(l**exp(l),360360)==0 and (l!=17 or N(x)%17==13)
def val(z,l):
 assert z!=0
 a=0
 while z%l==0:a+=1;z//=l
 return a
primes=[l for l in range(2,LIM+1) if prime(l)]
assert set(PROFILE)=={l for l in primes if l<=J}
assert all(prime(l) and l>9205 for l in EXTRA)
rows={l:PROFILE[l] if l<=J else next(x for x in range(1,l) if valid(l,x) and (N(x)%l==0 or N(x)%l>J)) for l in primes}
rows.update(EXTRA)
core=[1]*(J+1); groups=[1,1,1,1]; fac=[[],[],[],[]]
for l,x in rows.items():
 e=exp(l);q=l**e
 assert 0<x<q and valid(l,x)
 n=N(x)%q
 for j in range(1,J+1):
  a=val((n-j)%q or q,l);assert a<e
  if j==52:assert a=={2:2,13:2,113:1}.get(l,0)
  if j==504:assert a=={2:6,3:2,7:1,113:1}.get(l,0)
  core[j]*=a+1
 a=val((n-9205)%q or q,l);assert a<e
 if a:
  z=[12*x-1,7*(12*x+1),1008*x*x+11,113]
  inds=[i for i,y in enumerate(z) if y%l==0];assert len(inds)==1
  i=inds[0];assert val(z[i],l)==a
  groups[i]*=l**a;fac[i].append([l,a])
counts=[0]+[core[j]*(3 if j==52 else 6 if j==504 else 4 if j in (165,1069) else 2) for j in range(1,J+1)]
assert all(counts[j]<=j+(1 if j>52 else 2) for j in range(1,J+1))
assert counts[52]==54 and counts[504]==504
assert rows[7]%7==4 and rows[113]%113==1
T=[math.prod(a+1 for _,a in f) for f in fac]
assert T==[16,12,4,2]
D=math.prod(groups);tau=math.prod(T)
assert 2*tau<=9207<8*tau
A,B,C,_=groups
threshold=max((A*A+1)//12+1,(B*B-7)//84+1,math.isqrt((C*C-11)//1008)+1)
assert A*A<12*threshold-1 and B*B<7*(12*threshold+1) and C*C<1008*threshold**2+11
assert not (A*A<12*(threshold-1)-1 and B*B<7*(12*(threshold-1)+1) and C*C<1008*(threshold-1)**2+11)
print(json.dumps({'prime_powers':len(rows),'checks':len(rows)*J,'selected_counts':[counts[j] for j in (52,165,504,1069,1080,1440)],'minimum_earlier_slack':min(j+1-counts[j] for j in range(53,J+1)),'target_factors':fac,'groups':list(map(str,groups)),'tau_groups':T,'D':str(D),'tau_D':tau,'paired_bound':2*tau,'separated_bound':8*tau,'threshold':str(threshold)},separators=(',',':')))

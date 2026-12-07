import json, math
from itertools import product
from collections import Counter
J=json.load(open('/mnt/data/w13-elevated13/python.json'))
M0,M=J['M0'],J['M']
remaining={tuple(k) for k,v in J['surviving_table']}

def f(t,a,p): return (2*pow(5460*pow(13,t,p),t-1,p)+2*pow(a,6,p)-2)%p

def crt(a,m,b,p): return a+m*((b-a)*pow(m,-1,p)%p)

def prime(p): return p>1 and all(p%d for d in range(2,math.isqrt(p)+1))

ps=[p for p in range(37,1000) if M0%(p-1)==0 and math.gcd(p,M)==1 and prime(p)]
shift={7:7,11:30,14:14,15:15}
seeds={}
for t in range(1,M0):
 if math.gcd(t,M0)!=1 or t%10!=9 or t%11 not in (2,9) or pow(t,6,13)!=1: continue
 b25=(2*pow(t,6,25)-2)%25
 if not any(k[0]==b25 for k in remaining):continue
 roots=[]
 for p in (17,19,31):
  roots.append({f(t,a,p):a for a in range(1,p)})
 for k in list(remaining):
  b,x,y,z=k
  if b!=b25 or x not in roots[0] or y not in roots[1] or z not in roots[2]:continue
  j=shift[y]
  for p in ps:
   a=next((a for a in range(1,p) if f(t,a,p)==j%p),None)
   if a is None:continue
   A=t; m=M0
   for q,b in [(17,roots[0][x]),(19,roots[1][y]),(31,roots[2][z]),(p,a)]:
    A=crt(A,m,b,q); m*=q
   assert math.gcd(A,m)==1 and m==M*p and f(A,A,p)==j%p
   seeds[k]=[A,m,p,j];remaining.remove(k);break
 if not remaining:break
print(json.dumps({'covered':len(seeds),'uncovered':sorted(remaining),'extra_prime_counts':dict(sorted(Counter(v[2] for v in seeds.values()).items())), 'seed_table':[[list(k),v] for k,v in sorted(seeds.items())]},sort_keys=True,separators=(',',':')))

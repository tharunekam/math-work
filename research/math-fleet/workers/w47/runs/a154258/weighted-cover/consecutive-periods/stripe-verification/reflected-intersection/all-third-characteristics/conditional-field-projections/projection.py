import json, math, sys
from collections import Counter,defaultdict
from pathlib import Path
S=1<<60
S3=1051250311061909060391*S//(1<<72)
S5=945152969694934163780*S//(1<<72)
pack=json.loads(Path('cloud-census-pack.json').read_text())
fields=[(41,40),(107,72),(241,240),(2161,80),(2521,120),(103681,144),(20641,240),(1601,160),(3041,160),(109441,180),(271,270),(811,270)]
def seq(p,limit):
 f=[0,1]
 while len(f)<=limit:f.append((f[-1]+f[-2])%p)
 return f
def phases(k):
 return [(h,g) for h in range(6) for g in range(6) if (h%3 or g%3) and int(h%3!=0 and g%3!=0)==k]
def beta(k,s):return int(pack['x'][7]['dyadic_survival'][k])+(pack['x'][4]['binary_prefix_lower'][k][s]-1112)*S//4096
def ceil(a,b):return (a+b-1)//b
def pre(p,T,k):
 O=T//math.gcd(T,12)
 d2=O&-O
 odd=O//d2
 assert odd in [3,5,15,45]
 I=max(4,d2);J=max(4,d2//2)
 # If the binary period has positive length, the true half-period is -I on
 # the state, so the square trace has the indicated binary period.
 dims=16*I*J
 fib=seq(p,12*max(I,J)*odd+12)
 lowF={pr:seq(pr,12*max(I,J)+12) for pr in (3,7,23)}
 uv=[];rows=defaultdict(list)
 if odd in [3,5]:
  den=odd**2*(S3 if odd==3 else S5)
 else:
  den=(10 if odd==15 else 90)*S
 for h,g in phases(k):
  if odd in [15,45]:
   assert d2==1
   ph=defaultdict(Counter)
   for i in range(odd):
    for j in range(odd):ph[(fib[2*h+12*i]+fib[2*g+12*j]**2)%p][5*(i%5)+j%5]+=1
   maxima={r:sum(sorted(ct.values(),reverse=True)[:5]) for r,ct in ph.items()}
  for a in range(I):
   for b in range(J):
    l=len(uv);uv.append(tuple((lowF[pr][2*h+12*a]+lowF[pr][2*g+12*b]**2)%pr for pr in [3,7,23]))
    if odd in [3,5]:
     z=Counter((fib[2*h+12*i]+fib[2*g+12*j]**2)%p for i in range(a,I*odd,I) for j in range(b,J*odd,J))
    else:z=maxima
    for r,num in z.items():rows[r].append((l,min(num*S,den)))
 capmin=min(beta(k,s) for s in range(483))
 risky={r:items for r,items in rows.items() if sum(v for l,v in items)*S*8>dims*capmin*den}
 # Each individual raw capacity of a binary label that passes 3, 7, 23 is 1/dims.
 for r,items in risky.items():items.sort(key=lambda v:-v[1])
 results=[]
 for s in range(483):
  sig=s%3,s//3%7,s//21
  active=[all(a!=b for a,b in zip(v,sig)) for v in uv]
  mass=dims*beta(k,s)
  bins=Counter()
  for rows in risky.values():
   remain=mass;weighted=0
   for l,n in rows:
    if active[l]:
     take=min(remain,S);weighted+=take*n;remain-=take
     if remain==0:break
   val=ceil(weighted*S,mass*den)
   if val>S//8:bins[val]+=1
  results.append([[str(v),n] for v,n in sorted(bins.items())])
 return results
for p,T in fields:
 z=[pre(p,T,k) for k in [0,1]]
 Path('projection-'+str(p)+'.json').write_text(json.dumps(z,separators=(',',':')))
 print(p,[max([int(x[0]) for row in k for x in row]or[0])/S for k in z],flush=True)

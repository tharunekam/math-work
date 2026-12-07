from pathlib import Path
from collections import Counter
from math import gcd
import json
import sys
S=1<<60
S3=1051250311061909060391*S//(1<<72)
S5=945152969694934163780*S//(1<<72)
ceil=lambda a,b: (a+b-1)//b
pack=json.loads(Path('cloud-census-pack.json').read_text())
centers=(41,107);C={41,107,181,241,541,2161,2521,103681};sparse={109441,10783342081}
# This table is produced by an independent exact Fibonacci-grid verifier.
extra=json.loads(Path('extra-slice.json').read_text())
sliceCap={}
for p,T,B,J,K,k,m in extra:
 den=K*K
 odd=S
 for q,sq in [(3,S3),(5,S5)]:
  if K%q==0:odd=odd*sq//S
 upper=ceil(m*S*S,den*odd)
 sliceCap[p,k]=upper
expected={1800,1920,2160,2400,2880,3600,4320,5760,7200}
H=[145630890594477297,144406941413828883]
limit=[799987068183773184,853678419991330816]
D=2*S*S*41*107
num=[0,0];failure=[0,0];rows=[];removed=set();active=set()
f=iter(Path('final-input.tsv').read_text().splitlines());assert next(f).split()==['966',str(S)]
def cutoff(r,k):
 d=r['d'];u=int(r['cap'][k])
 for q,sq,mini in [(3,S3,27),(5,S5,25)]:
  power=1;n=d
  while n%q==0:power*=q;n//=q
  if power>=mini:
   u=min(u,ceil(S*S,mini*sq),ceil(2*S*S,power*sq))
 return u
for idx,line in enumerate(f):
 k,sig,original,delta,n=map(int,line.split());assert (k,sig)==divmod(idx,483)
 curves={};highest=0
 for j in range(n):
  p,m,*xs=map(int,next(f).split());assert len(xs)==2*m
  if p in centers:
   curve=[(int(x),int(v)) for x,v in zip(xs[::2],xs[1::2])]
   curve.append((S//8,p-sum(v for x,v in curve)));curves[p]=curve
   assert max(x for x,v in curve if v)<=limit[k]
  elif p not in (C|sparse):
   u=max([S//8]+xs[::2]);u=min(u,sliceCap.get((p,k),S));highest=max(highest,u)
 assert highest<=H[k] and limit[k]+2*H[k]<S
 def risk(threshold):
  a=sum(m for x,m in curves[41] if x<threshold)
  b=sum(m for x,m in curves[107] if x<threshold)
  return 41*107-a*b
 beta=int(pack['x'][7]['dyadic_survival'][k])+(pack['x'][4]['binary_prefix_lower'][k][sig]-1112)*S//4096
 one=0;mass=0;worst=0
 for r in pack['tail']:
  d=r['d'];u=cutoff(r,k)
  if d==800:removed.add(d);continue
  if u<=S//8:removed.add(d);continue
  active.add(d);assert d in expected and d%40==0 and int(r['bound'])>=(1<<32) and (d in {4320,5760,7200} or int(r['bound'])>=(1<<36))
  odd=S
  for q,t in [(3,S3),(5,S5)]:
   if d%q==0:odd=odd*t//S
  residue_count=8*S*S//(beta*odd)
  amount=ceil(int(r['slots'])*residue_count*S,1+(1<<36))
  one+=amount*risk(S-u-H[k]);mass+=amount;worst=max(worst,u)
 assert mass<=delta
 # Pairwise independent bad events for distinct large primes; the known binary signature and center residues are fixed.
 two=mass*mass*risk(S-2*worst)
 loss=2*S*one+two;assert 0<=loss<=D
 num[k]+=D-loss;failure[k]+=loss;rows.append([k,sig,str(one),str(mass),risk(S-2*worst),str(loss)])
assert len(rows)==966 and active==expected
result={'denominator_per_parity':str(483*D),'numerators_by_parity':list(map(str,num)),'denominator_both':str(966*D),'numerator_both':str(sum(num)),'per_parity_loss_numerators':list(map(str,failure)),'remaining_orders':sorted(active),'eliminated_orders':sorted(removed),'rows':rows}
print(json.dumps(result,separators=(',',':')))

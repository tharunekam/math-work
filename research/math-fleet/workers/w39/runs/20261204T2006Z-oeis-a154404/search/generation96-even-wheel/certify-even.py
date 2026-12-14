"""Generate a complete integer certificate for the G96 minimum. Factorint is used only to find witnesses; verify-even.mjs checks them without trusting its primality tests."""
import json, math, sys
from collections import Counter
from pathlib import Path
from sympy import factorint, isprime, primerange
n=int(sys.argv[1]) if len(sys.argv)>1 else 2200190799270388
F=[0,1]; C=[1]
while F[-1]+3<=n: F.append(F[-1]+F[-2])
while C[-1]+3<=n:
 t=len(C); C.append(math.comb(2*t,t)//(t+1))
pairs={}
for s in range(2,len(F)):
 for t in range(1,len(C)):
  p=n-F[s]-C[t]
  if p>=3:pairs.setdefault(p,[]).append([s,t])
assert len(pairs)==2134 and sum(map(len,pairs.values()))==2143
nodes={}
def prime_packet(p):
 if p==2:return
 if p in nodes:return
 fac={int(q):int(e) for q,e in factorint(p-1).items()}
 assert math.prod(q**e for q,e in fac.items())==p-1
 for q in fac:prime_packet(q)
 a=2
 while not (pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac)):a+=1
 nodes[p]=[a,[[str(q),e] for q,e in sorted(fac.items())]]
classes=[];winners=[];stats=Counter();small=list(primerange(3,4094))
for p in sorted(pairs):
 if p%2==0:stats['even']+=1;continue
 d=next((int(q) for q in small if p%q==0 and q<p),None)
 if d is not None:classes.append(d);stats['divisor']+=1;continue
 if isprime(p):
  classes.append(0);stats['prime']+=1;prime_packet(p);winners.extend([str(p),s,t] for s,t in pairs[p]);continue
 a=next((a for a in range(2,100) if pow(a,p-1,p)!=1),None)
 if a is not None:classes.append(-a);stats['fermat']+=1;continue
 fac=factorint(p);d=int(next(q for q in fac if 1<q<p));assert p%d==0
 classes.append(d);stats['extra_divisor']+=1
assert len(winners)==16
packet={'n':str(n),'odd_residuals_sorted_codes':classes,'prime_nodes':{str(p):nodes[p] for p in sorted(nodes)},'winners':winners}
Path('certificate.json').write_text(json.dumps(packet,separators=(',',':'))+'\n')
print(json.dumps(dict(n=str(n),pairs=sum(map(len,pairs.values())),distinct=len(pairs),classification=stats,nonbase_lucas_nodes=len(nodes),winners=winners),indent=2))

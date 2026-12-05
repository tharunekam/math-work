"""Encode the 102-cell orientation lemma using only the original progression constraints and explicit prefix geometry."""
from pathlib import Path
import itertools,subprocess,time,sys,json,hashlib
D=Path(__file__).resolve().parent
w=[4,4,4,4,4,4,4,4,4,3,4,4,3,3,4,3,2,1,1,1,1,1,1,1,2,2,1,1,1,1,1,-1];values=w+[0]+[-i for i in reversed(w)]
base=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,51) for a in range(102-2*d)]
base += [[a+t*d+1 for t in range(17)] for d in range(1,7) for a in range(102-16*d)]
base += [[-(b+i+1)] for b in (0,17,34) for i in range(3)]
base += [[-(i+1),-(j+1)] for b in (0,17) for i,j in itertools.combinations(range(b+3,b+17),2)]
# A 17-run between two successive singleton reds forces relative order.
order=[[-(3+i+1),-(20+j+1)] for i,j in itertools.combinations(range(14),2)]
class Formula:
 def __init__(self,initial):self.r=list(initial);self.n=102
 def new(self):self.n+=1;return self.n
 def at_most(self,lits,threshold):
  prev=[None]*(threshold+1)
  for lit,weight in lits:
   if weight==0:continue
   cur=[self.new() for _ in range(threshold)]
   for t in range(1,threshold+1):
    if t<=weight:self.r.append([-lit,cur[t-1]])
    elif prev[t-weight] is not None:self.r.append([-lit,-prev[t-weight],cur[t-1]])
    if prev[t] is not None:self.r.append([-prev[t],cur[t-1]])
   if weight>threshold:self.r.append([-lit])
   elif prev[threshold+1-weight] is not None:self.r.append([-lit,-prev[threshold+1-weight]])
   prev=[None]+cur
 def check(self,name):
  out=D/(name+'.cnf');trace=D/(name+'.lrat')
  out.write_text(f'p cnf {self.n} {len(self.r)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in self.r))
  solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
  time0=time.monotonic()
  with (D/(name+'.log')).open('w') as f:p=subprocess.run([solver,'--lrat','--no-binary',str(out),str(trace)],stdout=f,stderr=subprocess.STDOUT,timeout=80)
  print(name,p.returncode,len(self.r),self.n,trace.stat().st_size,round(time.monotonic()-time0,3),flush=True)
for order_flag in (True,False):
 for shift in (0,4):
  # score<=0 is equivalent to a nonnegative pseudo-Boolean bound.
  # If shift=4, adding 4 to every coefficient uses that precisely 6 central cells are red.
  F=Formula(base+(order if order_flag else []))
  F.at_most([(38+i,1) for i in range(65)],6)
  c=[v+shift for v in values];limit=6*shift+sum(-x for x in c if x<0)
  terms=[(38+i if x>=0 else -(38+i),abs(x)) for i,x in enumerate(c) if x]
  F.at_most(terms,limit)
  F.check(f'weighted102-{int(order_flag)}-{shift}')

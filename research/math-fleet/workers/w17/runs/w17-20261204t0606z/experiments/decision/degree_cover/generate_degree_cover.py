"""Exact linear cover by fixed feasible halves near the Vega minimum maximum degree."""
import argparse
import subprocess
import time
from fractions import Fraction as F
from pathlib import Path
from equality_face import N,MAXI,ALL,MEM,Solver,rational,MAX_BLOW
P=Path(__file__).resolve().parent
ap=argparse.ArgumentParser();ap.add_argument('--clone',action='store_true');ap.add_argument('--deletion',action='store_true');ap.add_argument('--degree',default='341/1000');ap.add_argument('--timeout',type=int,default=3000);ap.add_argument('--limit',type=int,default=4000);ap.add_argument('--grid',type=int,default=1000);a=ap.parse_args()
z=Solver();z.run(f'(set-logic QF_LRA)(set-option :timeout {a.timeout})')
z.run(''.join(f'(declare-const w{i} Real)(assert (>= w{i} 0))' for i in range(16)));m=z.mass
z.run(f'(assert (= {m(ALL)} 1))')
z.run(''.join(f'(assert (<= {m(k)} {rational(a.degree)}))' for k in N))
# Include the hypotheses of H1. Weak inequalities extend to the closure.
z.run(''.join(f'(assert (<= {m(k)} (/ 2 5)))' for k in MAXI));z.run(f'(assert (<= {m(255)} (/ 1 2)))(assert (<= {m(38144)} {m(27136)}))')
if a.deletion:z.run(''.join(f'(assert (> {m(ALL^blow)} (/ 1 300)))' for blow in MAX_BLOW))
p=subprocess.Popen([str(P/'half_oracle')],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
D=a.grid
def oracle(w,delta):
 c=[max(0,(D*v).__floor__()-delta) for v in w]
 print(D,*c,file=p.stdin,flush=True)
 out=p.stdout.readline().strip();c0=out.split()
 if out=='none':return None
 q=int(c0[0]);s=list(map(int,c0[1:]))
 assert len(s)==16 and sum(s)*2==D and all(F(i,D)<=v for i,v in zip(s,w))
 assert q==sum(s[u]*s[v] for u in range(16) for v in MEM(N[u]))
 return (q,s)
def groups(s):
 U=sum(1<<i for i,v in enumerate(s) if v)
 parts={}
 for i in MEM(U):parts.setdefault(N[i]&U,0);parts[N[i]&U]|=1<<i
 seeds=list(parts.values());h=[sum(s[v] for v in MEM(k)) for k in seeds]
 forbidden=[sum((1<<j) for j,kk in enumerate(seeds) if not(kk & N[MEM(k)[0]])) for k in seeds]
 unused=MEM(ALL^U);out=set()
 for order in [unused,list(reversed(unused))]:
  for rev in [False,True]:
   cs=seeds.copy()
   for u in order:
    candidates=[k for k in range(len(cs)) if all(not(N[u]&cs[j]) for j in MEM(forbidden[k]))]
    if candidates:
     a=(min if rev else max)(candidates,key=lambda k:h[k]/cs[k].bit_count())
     cs[a]|=1<<u
   # Direct check: every allowed edge in extended groups was also in quotient.
   for k in range(len(cs)):
    assert all(not any(N[u]&cs[j] for u in MEM(cs[k])) for j in MEM(forbidden[k]))
   out.add(tuple(zip(cs,h)))
 return out
t0=time.monotonic()
for k in range(a.limit):
 r=z.run('(check-sat)')
 if r!='sat':print('end',r,k,'time',round(time.monotonic()-t0,1),flush=True);break
 w=z.model();ret=None
 for d in [16,8,4,2,1,0]:
  v=oracle(w,d)
  if v and 25*v[0]<=D*D:ret=v;break
 if not ret:
  print('need finer grid/alternate certificate',w,flush=True);break
 q,s=ret
 if a.clone:
  for cs in groups(s):
   z.run('(assert (or '+' '.join(f'(< {m(c)} {rational(F(v,D))})' for c,v in cs)+'))')
 else:
  z.run('(assert (or '+' '.join(f'(< w{v} {rational(F(vv,D))})' for v,vv in enumerate(s) if vv)+'))')
 print('witness',k,q,d,','.join(map(str,s)),flush=True)
p.terminate()

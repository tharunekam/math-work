"""Exact necessary alpha=2/5 equality clauses for triangle-free edge augmentations."""
from equality_face import Solver,N,MAXI,MEM
from fractions import Fraction as F
import itertools,sys
S=int(sys.argv[1]); V=MEM(S)
z=Solver();z.run('(set-logic QF_LRA)(set-option :timeout 30000)')
z.run(''.join(f'(declare-const w{v} Real)(assert ({" >" if v in V else "="} w{v} 0))' for v in range(16)))
m=z.mass
z.run(f'(assert (= {m(S)} 10))')
orig={S&I for I in MAXI};orig={I for I in orig if not any(I!=J and I&J==I for J in orig)}
z.run(''.join(f'(assert (<= {m(I)} 4))' for I in orig))
z.run('(assert (or '+' '.join(f'(= {m(I)} 4)' for I in orig)+'))')
add=[(a,b) for a,b in itertools.combinations(V,2) if not N[a]>>b&1 and not N[a]&N[b]&S]
subs=[k for k in range(1<<16) if k&S==k]
count=0
for a in range(1<<len(add)):
 R=N.copy()
 for ei,(u,v) in enumerate(add):
  if a>>ei&1:R[u]|=1<<v;R[v]|=1<<u
 if any(R[u]&R[v]&S for u in V for v in MEM(R[u]&S)):continue
 count+=1
 inds=[I for I in subs if all(not R[v]&I for v in MEM(I))]
 for I in orig:
  if I not in inds:continue
  feas=[];ties=[]
  for J in inds:
   if not J or I&J:continue
   prices={I&R[v] for v in MEM(J)}
   inside=' '.join(f'(<= {m(p)} 2)' for p in prices)
   qual=f'(and (>= {m(J)} 1) {inside})';feas.append(qual)
   tie=' '.join(f'(= {m(p)} 2)' for p in prices)
   ties.append(f'(=> {qual} (and {tie}))')
  z.run(f'(assert (=> (= {m(I)} 4) (and (or {" ".join(feas)}) {" ".join(ties)})))')
print('support',S,'completions',count,'add',add,flush=True)
ret=z.run('(check-sat)');print(ret,flush=True)
if ret=='sat':
 w=z.model(); print('weights',[str(w[v]/10) for v in V],flush=True)
 possible=[]
 for I in orig:
  z.run('(push)'+f'(assert (= {m(I)} 4))')
  q=z.run('(check-sat)');z.run('(pop)')
  if q=='sat':possible.append(I)
  elif q!='unsat':print('unknown base',I)
 print('possible bases',possible,flush=True)

from weighted_four import *
from tempfile import NamedTemporaryFile
import subprocess
def runseed(idx,D0,L,U,H,lev):
 v,D,p0,K=seed_parameters(L,U);p1,p2=add(p0,K[0]),add(p0,K[1])
 b=lambda P:(P[1]+4*D)/(8*D)
 b1,b2=b(p1),b(p2)
 assert 0<b1<v<1 and 0<b2<v and root3((b1-v)/(b2-v))==U[0]/L[0]
 with NamedTemporaryFile(mode='w',dir='.') as f:
  print(D,file=f)
  for x,y in [p0,p1,p2]+K+[K[0]]:print(x,y,file=f)
  f.flush()
  pr=subprocess.run(['./weighted_seed_sieve',str(H),str(lev),'0',f.name],capture_output=True,text=True,check=True)
 coeffs=[tuple(map(int,s.split()))[:3] for s in pr.stdout.splitlines()]
 marks={(0,0,0),(1,0,0),(0,1,0)}
 assert marks<=set(coeffs)
 stats=Counter({'seeds':1,'vectors':(2*H+1)**3,'survivors':len(coeffs)})
 for C in coeffs:
  if C in marks:continue
  P=p0
  for n,k in zip(C,K):
   if n:P=add(P,small_mult(k if n>0 else neg(k),abs(n)))
  if P in (None,p0,p1,p2):stats['old_or_infinite']+=1;continue
  bj=b(P);q=root3((b1-v)/(bj-v))
  if q is None:stats['noncube']+=1;continue
  s=root3(bj/v);r=root3((1-bj)/(1-v));assert s is not None and r is not None
  roots=[L[0],U[0],q*L[0],L[1],U[1],q*s*L[0],L[2],U[2],q*r*L[0]]
  assert all(roots[i*3+j]**3+roots[0]**3==roots[i*3]**3+roots[j]**3 for i in range(3) for j in range(3))
  if len(set(roots))<9:stats['repeated']+=1;continue
  print('FULLGRID',idx,D0,C,roots,'positive',min(roots)>0,flush=True);stats['signed_witnesses']+=1
 return stats
if __name__=='__main__':
 H,lev=map(int,sys.argv[1:]);total=Counter()
 for i,(D,L,U) in enumerate(json.loads(Path('weighted_positive_seeds.json').read_text())):
  stats=runseed(i,D,list(map(F,L)),list(map(F,U)),H,lev);total.update(stats)
  print(i,D,dict(stats),flush=True)
 print('TOTAL',dict(total),flush=True)

"""Build a balanced, reversible finite count certificate for the 139-cell early-red obstruction."""
from pathlib import Path
import sys,subprocess,time,hashlib,json
base=Path(__file__).resolve().parent
mode=sys.argv[1]
N=139
C=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,70) for a in range(N-2*d)]
C += [[a+j*d+1 for j in range(17)] for d in range(1,9) for a in range(N-16*d)]
C += [[-1],[-70],[-139],list(range(1,10))]
n=N; nodes=[]
def neg(x):return not x if type(x)==bool else -x
def clause(*ls):
 v=[]
 for k in ls:
  if k is True:return
  if k is False:continue
  if -k in v:return
  if k not in v:v.append(k)
 C.append(v)
def join(x,y):
 global n
 s,w,L=x;s2,v,R=y;assert s+w==s2
 zlen=min(w+v,12);Z=[True]+list(range(n+1,n+1+zlen));n+=zlen
 for i in range(len(L)):
  for j in range(len(R)):
   if i+j:clause(neg(L[i]),neg(R[j]),Z[min(i+j,zlen)])
   k=i+j+1
   if k<=zlen:clause(L[i+1] if i+1<len(L) else False,R[j+1] if j+1<len(R) else False,neg(Z[k]))
 nodes.append(dict(start=s,length=w+v,left=w,right=v,first=Z[1],width=zlen));return s,w+v,Z
def rec(seq):
 if len(seq)==1:return seq[0]
 m=len(seq)//2;return join(rec(seq[:m]),rec(seq[m:]))
leaves=[(i,1,[True,i+1]) for i in range(N)]
if mode=='plain':top=rec(leaves)
else:
 bs=[rec(leaves[o:o+17]) for o in range(0,N,17)]
 for s,w,x in bs:
  if w==17:
   clause(x[1]);clause(neg(x[5]))
 top=rec(bs)
clause(top[2][11]);clause(-top[2][12])
stem=base/('early139-tree-'+mode);cnf=stem.with_suffix('.cnf');log=stem.with_suffix('.log');trace=stem.with_suffix('.lrat')
cnf.write_text(f'p cnf {n} {len(C)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in C))
stem.with_suffix('.json').write_text(json.dumps(nodes,separators=(',',':'))+'\n')
print(mode,n,len(C),hashlib.sha256(cnf.read_bytes()).hexdigest(),flush=True)
solver='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical'
t=time.monotonic()
try:
 with log.open('w') as f:r=subprocess.run([solver,'-c','450000','--lrat','--no-binary',str(cnf),str(trace)],stdout=f,timeout=150)
 print('exit',r.returncode,'elapsed',round(time.monotonic()-t,2),'proof_bytes',trace.stat().st_size,flush=True)
except subprocess.TimeoutExpired:print('inconclusive',flush=True)

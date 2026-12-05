"""Derive the prime implicates in literal triple variables of the anchored induced order types."""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
import sys,time,subprocess,re,json,hashlib
Q=Path(__file__).resolve().parent;CERT=Q.parent if (Q.parent/'central_search.py').exists() else Q.parent/'certificate';sys.path.insert(0,str(CERT));from central_search import formula,PARENT,solver
from anchor_types import finite_orders
def generate(width):
 _,variables,r,_=formula(PARENT,2);ids={x:i for i,x in enumerate(variables,1)};base={tuple(sorted(v)) for _,v in r};additional=set();counts={}
 for n in range(1,4):
  for left in range(n+1):
   f,ms=finite_orders(n,left);tri=list(f);cols=[[sum(1<<i for i,m in enumerate(ms) if bool(m&f[t])==b) for b in (False,True)] for t in tri]; outside=set(range(left))|set(range(left+4,n+4)); loci=[set(t)&outside for t in tri]; present={k for k,t in enumerate(tri) if loci[k]}; allmask=(1<<len(ms))-1
   local=[]
   for size in range(1,width+1):
    for vs in combinations(present,size):
     if set.union(*(loci[k] for k in vs))!=outside:continue
     for bs in product((0,1),repeat=size):
      sets=[cols[k][b] for k,b in zip(vs,bs)]; M=allmask
      for s in sets:M&=s
      if M:continue
      if any(not (allmask if size==1 else (sets[(j+1)%size] if size==2 else sets[(j+1)%3]&sets[(j+2)%3])) for j in range(size)):continue
      local.append(tuple((tri[k],-1 if b else 1) for k,b in zip(vs,bs)))
   counts[n,left]=len(local)
   for early in combinations(range(6),left):
    for late in combinations(range(10,16),n-left):
     pts=(*early,6,7,8,9,*late)
     for clause in local:
      c=tuple(sorted(sign*ids['color',*(pts[i] for i in key)] for key,sign in clause))
      if c not in base:additional.add(c)
 return variables,[v for _,v in r],sorted(additional),counts
def check(w):
 v,base,ext,counts=generate(w); data=(f'p cnf {len(v)} {len(base)+len(ext)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in base+ext)).encode(); print('derived',w,'patterns',counts,'net',dict(Counter(map(len,ext))),flush=True);t=time.monotonic();p=subprocess.run(['nice','-n','7',solver(),'--plain','--stabilizeonly','--no-chrono','-t','75','-c','65000'],input=data,capture_output=True);h=re.search(rb'(?m)^c conflicts:\s*(\d+)',p.stdout);o={'width':w,'exit':p.returncode,'derived_short_clauses':dict(Counter(map(len,ext))),'cnf_sha256':hashlib.sha256(data).hexdigest(),'conflicts':int(h[1]) if h else None,'seconds':round(time.monotonic()-t,2)};print(o,flush=True);(Q/f'prime-{w}.json').write_text(json.dumps(o,indent=2)+'\n')
if __name__=='__main__':
 for w in sys.argv[1:]:check(int(w))


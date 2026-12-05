"""Direct H2 experiment using its registered existence of a monochromatic negative five-set."""
from itertools import combinations
from pathlib import Path
from hashlib import sha256
from time import monotonic
import json,re,sys,subprocess
from lex import CERT,solver
from central_search import formula,SPLIT
Q=Path(__file__).resolve().parent/'h2-direct';Q.mkdir(exist_ok=True)
def inputs(mode):
 u,v,rows,raw=formula(SPLIT,2);ix={a:i for i,a in enumerate(v,1)};base=[c for _,c in rows];n=len(v);extra=[];allowed=[]
 for t in combinations(range(16),5):
  if any(sign and all(j in t for j in (a,b,c)) for a,b,c,sign in u):continue
  allowed.append(t)
 col=lambda t:ix[('color',*t)];lo=[ix['auxiliary',4,a,b] for a,b in sorted(set((t[0],t[4]) for t in allowed))]
 if mode!='off':extra.append(tuple(lo))
 if mode not in ['off','ends']:
  mark=[n+i for i in range(1,len(allowed)+1)];n=mark[-1]
  extra.append(tuple(mark))
  local={}
  for h,t in zip(mark,allowed):
   a,b,c,d,e=t; cs=list(combinations(t,3)) if 'full' in mode else [t[:3],t[1:4],t[2:]]
   for q in cs:extra.append((-h,-col(q)))
   if 'six' in mode:
    for x in range(16):
     if x in t:continue
     six=sorted((*t,x));needed=[tuple(six[i:i+3]) for i in range(4) if x in six[i:i+3]]
     assert 1<=len(needed)<=3
     extra.append((-h,*map(col,needed)))
   if 'join' in mode:
    for x in range(a+1,e):extra.append((-h,-col((a,x,e))))
    for i,j in ((0,3),(1,4),(0,4)):extra.append((-h,-ix['auxiliary',3,t[i],t[j]]))
   if 'end' in mode:extra.append((-h,ix['auxiliary',4,a,e]))
   if 'groups' in mode:local.setdefault((a,e),[]).append(h)
  if local:
   ids=[];prev=[]
   for (a,b),ms in local.items():
    n+=1;g=n;ids.append(g);extra.append((-g,*ms));extra.extend([(-k,g) for k in ms]);extra.append((-g,ix['auxiliary',4,a,b]))
   extra.append(tuple(ids))
   if 'one' in mode:
    # Sequential at-most-one for the selected endpoint; use a single chosen witness in the interpretation.
    for j,g in enumerate(ids):
     n+=1;z=n;extra.append((-g,z))
     if prev:extra.extend([(-prev[-1],z),(-g,-prev[-1])])
     prev.append(z)
 if 'first' in mode: base=extra+base
 else:base+=extra
 return ('p cnf %d %d\n'%(n,len(base))+''.join(' '.join(map(str,c))+' 0\n' for c in base)).encode(),len(allowed),len(extra)
def trial(mode):
 d,n,c=inputs(mode);start=monotonic();r=subprocess.run([solver(),'--plain','--stabilizeonly','--no-chrono','-c','36500','-t','65'],input=d,capture_output=True);m=re.search(rb'(?m)^c conflicts:\s*(\d+)',r.stdout);ans={'mode':mode,'canonical_reduction_blob':SPLIT,'canonical_child':2,'signed_raw_witnesses':n,'extra_clauses':c,'sha256':sha256(d).hexdigest(),'exit':r.returncode,'conflicts':int(m[1]) if m else None,'seconds':round(monotonic()-start,2)};(Q/(mode+'.json')).write_text(json.dumps(ans,indent=2)+'\n');print(ans,flush=True)
if __name__=='__main__':
 for mode in sys.argv[1:]:trial(mode)


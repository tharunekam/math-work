"""Add a kernel-justified lexicographic reflection representative to the primitive W386 clauses."""
import gzip,sys,itertools,json,re,subprocess,hashlib,time
from pathlib import Path
from collections import Counter
Q=Path(__file__).resolve().parent;CERT=Q.parent if (Q.parent/'central_search.py').exists() else Q.parent/'certificate';sys.path.insert(0,str(CERT));from central_search import formula,PARENT,SPLIT,solver
def build(mode):
 child=None
 if mode.startswith("H"):
  case,mode=mode.split("-");child=int(case[1:]);assert child in (1,3)
 _,v,r,raw=formula(SPLIT if child else PARENT,child or 2);ix={x:i for i,x in enumerate(v,1)};freq=Counter()
 with gzip.open(CERT/'central.trim.lrat.gz','rt') as f:
  for l in f:
   _,*vs=l.split(' 0 ',1)[0].split(); freq.update(abs(int(x)) for x in vs)
 reds=[];d=len(v);n=int(mode[1:]);rank=mode[0];pairs=[]
 for k,i in ix.items():
  if k[0]!='color':continue
  rev=ix[('color',*(15-x for x in k[:0:-1]))]
  if i<rev:pairs.append((i,rev))
 if rank=='f':pairs.sort(key=lambda t:-sum(freq[x] for x in t))
 if rank=='b':pairs.sort(key=lambda t:abs(sum(v[t[0]-1][1:])-22.5))
 if rank=='c':pairs.sort(key=lambda t:(-(sum(x in (6,7,8,9) for x in v[t[0]-1][1:])), -sum(freq[x] for x in t)))
 pre=None
 for i,j in pairs[:n]:
  base=[-pre] if pre else [];reds.append((*base,-i,j));d+=1;t=d;reds.extend([(*base,i,j,t),(*base,-i,-j,t)]);pre=t
 rows=[c for _,c in r]+reds;data=(f'p cnf {d} {len(rows)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in rows)).encode();return data,len(reds)
if __name__=='__main__':
 for m in sys.argv[1:]:
  data,k=build(m);t=time.monotonic();p=subprocess.run(['nice','-n','7',solver(),'--plain','--stabilizeonly','--no-chrono','-t','75','-c','55000'],input=data,capture_output=True);h=re.search(rb'(?m)^c conflicts:\s*(\d+)',p.stdout);o={'mode':m,'exit':p.returncode,'rows':k,'conflicts':int(h[1]) if h else None,'seconds':round(time.monotonic()-t,2),'cnf_sha256':hashlib.sha256(data).hexdigest()};print(o,flush=True);(Q/('lex-'+m+'.json')).write_text(json.dumps(o,indent=2)+'\n')


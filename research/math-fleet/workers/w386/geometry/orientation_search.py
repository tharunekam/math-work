"""Screen alternative orientations of the same reflection-representative theorem, under a fixed conflict cutoff."""
from pathlib import Path
import gzip,hashlib,re,json,subprocess,sys,time
from lex import build,solver,CERT
from central_search import formula,SPLIT
Q=Path(__file__).resolve().parent
case,rank,number,limit=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
m=case+'-'+rank+str(number);data,_=build(m);lines=data.decode().splitlines();_,vs,base,_=formula(SPLIT,int(case[1]));g=len(base);extra=[tuple(map(int,l.split()[:-1])) for l in lines[g+1:]];N=len(vs);pairs=[(-extra[3*i][-2],extra[3*i][-1]) for i in range(number)]
basebytes=(''.join(l+'\n' for l in lines[:g+1])).encode();result=[];dest=Q/(m+'-orientation-scan.json')
if dest.is_file():result=json.loads(dest.read_text())
for flag in map(int,sys.argv[5:]):
 if any(x['flag']==flag for x in result):continue
 ext=[]
 for i,(u,v) in enumerate(pairs):
  if (flag>>i)&1:u,v=v,u
  p=[] if not i else [-N-i];new=N+i+1;ext += [p+[-u,v],p+[u,v,new],p+[-u,-v,new]]
 raw=basebytes+''.join(' '.join(map(str,row))+' 0\n' for row in ext).encode();start=time.monotonic()
 run=subprocess.run([solver(),'--plain','--stabilizeonly','--no-chrono','-c',str(limit),'-t','40'],input=raw,capture_output=True)
 z=re.search(rb'(?m)^c conflicts:\s*(\d+)',run.stdout);r={'flag':flag,'exit':run.returncode,'conflicts':int(z[1]) if z else None,'seconds':round(time.monotonic()-start,1),'cnf_sha256':hashlib.sha256(raw).hexdigest()}
 result.append(r);dest.write_text(json.dumps(result,indent=2)+'\n');print(m,r,flush=True)


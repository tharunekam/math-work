from pathlib import Path
import json,subprocess
from profile import hist,domain
P=Path(__file__).resolve().parent
rows=[];labels={}
for H in range(25,33):
 for i,U in enumerate(hist(18,-5,5,69-2*H)):
  profiles={u:sorted({tuple(a[:3]) for a in domain(H,U,u)}) for u in set(U)}
  rows.append(f'{H} {i}')
  for u in U:
   opts=profiles[u]
   rows.append(str(len(opts))+' '+' '.join(' '.join(map(str,x)) for x in opts))
  labels[H,i]=list(U)
run=subprocess.run([P/'fast-profile'],input='\n'.join(rows),text=True,capture_output=True,check=True)
remaining={};counts={}
for line in run.stdout.splitlines():
 H,i,ok=map(int,line.split());counts[H]=counts.get(H,0)+1
 if ok:remaining.setdefault(H,[]).append(labels[H,i])
print(json.dumps({'tested':counts,'surviving':{h:len(remaining.get(h,[])) for h in counts},'profiles':remaining},indent=1))

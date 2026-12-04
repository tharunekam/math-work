import argparse,json,subprocess
from pathlib import Path
from search_cap import HERE,tile_library
from verify_orbit import certify
p=argparse.ArgumentParser();p.add_argument('states',nargs='+');p.add_argument('--q',type=int,nargs='+',required=True);p.add_argument('--r',type=int,default=30);p.add_argument('--k',type=int,default=5);p.add_argument('--oddk',type=int,default=6);p.add_argument('--seconds',type=int,default=100);p.add_argument('--nodes',type=int,default=700);p.add_argument('--seed',type=int,default=3);a=p.parse_args();tiles=[]
for den,lib in [(1,tile_library(a.r,a.k)),(2,[t for t in json.loads((HERE/'fullodd63.json').read_text()) if len(t)<=a.oddk])]:
 for t in lib:
  R=abs(t[-1]);
  for s in [-1,1]:tiles.append([((R+s*d)//den,(R-s*d)//den)for d in t])
rs=[[len(tiles),a.seconds,a.nodes,a.seed,10,len(a.q)],a.q,*[[len(t),*(v for e in t for v in e)] for t in tiles]];z=subprocess.run([str(HERE/'tail-period'),*a.states],input='\n'.join(' '.join(map(str,r)) for r in rs)+'\n',text=True,capture_output=True,check=True);lines=iter(z.stdout.splitlines())
for l in lines:
 h=l.split()
 if h[0]=='CAP':
  B,q,sink,n,k=map(int,h[1:]);pre=[tuple(map(int,next(lines).split()))for _ in range(n)];per=[tuple(map(int,next(lines).split()))for _ in range(k)];v=certify(B,q,sink,pre,per);rec={'base':B,'q':q,'sink':sink,'prefix':pre,'period':per,'windings':v['windings_inward'],'verification':v,'search':vars(a)}
  with open(HERE/'capped-orbits.jsonl','a')as f:print(json.dumps(rec),file=f)
  print('VERIFIED',B,q,sink,v['windings_inward'],flush=True)
 else:
  print(l,flush=True)
  with open(HERE/'tail-period-search.jsonl','a')as f:print(json.dumps({'params':vars(a),'result':l}),file=f)

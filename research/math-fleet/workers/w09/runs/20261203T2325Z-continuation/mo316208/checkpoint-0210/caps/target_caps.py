import argparse,json,subprocess
from pathlib import Path
from search_cap import HERE,tile_library
from verify_orbit import certify
p=argparse.ArgumentParser();p.add_argument('targets',nargs='+');p.add_argument('--Ls',type=int,nargs='+',default=list(range(5,35)));p.add_argument('--r',type=int,default=27);p.add_argument('--k',type=int,default=5);p.add_argument('--oddk',type=int,default=8);p.add_argument('--oddfile',default=str(HERE/'fullodd63.json'));p.add_argument('--seconds',type=int,default=70);p.add_argument('--nodes',type=int,default=1000);p.add_argument('--quota',type=int,default=10);p.add_argument('--seed',type=int,default=801);p.add_argument('--allflux',action='store_true');a=p.parse_args();tiles=[]
for den,lib in [(1,tile_library(a.r,a.k)),(2,[s for s in json.loads(Path(a.oddfile).read_text()) if len(s)<=a.oddk])]:
 for t in lib:
  R=abs(t[-1]);
  for sign in [-1,1]:tiles.append([((R+sign*d)//den,(R-sign*d)//den) for d in t])
rs=[[a.seed,a.seconds,a.nodes,a.quota,len(tiles),len(a.Ls),int(a.allflux)],a.Ls,*[[len(t),*(v for e in t for v in e)] for t in tiles]];z=subprocess.run([str(HERE/'target-caps'),*a.targets],input='\n'.join(' '.join(map(str,r))for r in rs)+'\n',text=True,capture_output=True,check=True);ls=iter(z.stdout.splitlines())
for l in ls:
 h=l.split()
 if h[0]=='CAP':
  B,q,sink,n,k=map(int,h[1:]);pre=[tuple(map(int,next(ls).split()))for _ in range(n)];per=[tuple(map(int,next(ls).split()))for _ in range(k)];v=certify(B,q,sink,pre,per);rec={'base':B,'q':q,'sink':sink,'prefix':pre,'period':per,'windings':v['windings_inward'],'verification':v,'search':vars(a)}
  with open(HERE/'capped-orbits.jsonl','a') as f:print(json.dumps(rec),file=f)
  print('VERIFIED',B,q,sink,v['windings_inward'],flush=True)
 else:
  print(l,flush=True)
  with open(HERE/'target-cap-runs.jsonl','a') as f:print(json.dumps({'params':vars(a),'result':l}),file=f)

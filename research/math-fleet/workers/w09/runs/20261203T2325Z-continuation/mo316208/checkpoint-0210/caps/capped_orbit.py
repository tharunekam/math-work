"""Extract periodic bulks together with a finite upper cap from a single frontier path."""
import argparse,json,subprocess
from pathlib import Path
from search_cap import HERE
p=argparse.ArgumentParser();p.add_argument('--r',type=int,default=21);p.add_argument('--k',type=int,default=5);p.add_argument('--odd',type=int,default=63);p.add_argument('--oddk',type=int,default=6);p.add_argument('--seconds',type=int,default=40);p.add_argument('--states',type=int,default=800000);p.add_argument('--seed',type=int,default=1);p.add_argument('--mode',type=int,default=0);p.add_argument('--maxq',type=int,default=160);p.add_argument('--out',type=int,default=25);p.add_argument('--mobile',action='store_true');p.add_argument('--exe');a=p.parse_args()
even=[t for t in json.loads((HERE.parent/'template'/'full_r30.json').read_text()) if len(t)<=a.k and abs(t[-1])<=a.r];odd=[t for t in json.loads((HERE/'fullodd63.json').read_text()) if len(t)<=a.oddk and abs(t[-1])<=a.odd];rows=[[len(even)+len(odd),a.seed,a.states,a.seconds,34,a.maxq,a.out,a.mode,int(a.mobile)],*[[len(t),*t] for t in even],*[[-len(t),*t]for t in odd]]
proc=subprocess.run([str(HERE/(a.exe or ('capped-orbit-mobile' if a.mobile else 'capped-orbit')))],input='\n'.join(' '.join(map(str,r))for r in rows)+'\n',text=True,capture_output=True,check=True);lines=iter(proc.stdout.splitlines());args=vars(a)
for l in lines:
 h=l.split()
 if h[0]=='CAP':
  B,Q,S,m,n,w,*winds=map(int,h[1:]);pre=[tuple(map(int,next(lines).split()))for _ in range(m)];per=[tuple(map(int,next(lines).split()))for _ in range(n)];d={'base':B,'q':Q,'sink':S,'prefix':pre,'period':per,'windings':winds,'search':args};
  with open(HERE/'capped-orbits.jsonl','a') as out:print(json.dumps(d),file=out)
  print('CAP',B,Q,winds,flush=True)
 else:
  with open(HERE/'capped-orbit-search.jsonl','a') as out:print(json.dumps(dict(search=args,result=l)),file=out)
  print(l,flush=True)

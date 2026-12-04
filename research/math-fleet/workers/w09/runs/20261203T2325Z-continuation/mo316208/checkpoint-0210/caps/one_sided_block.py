"""One-orbit candidate with sink s and a single extra source q+s per period block."""
import argparse,math,os,shutil,subprocess,tempfile,time,json
from collections import defaultdict
from pathlib import Path
from search_cap import HERE
from search import CADICAL,Formula,moduli,simplify,encode_residue
from verify_orbit import certify

def model(q):
 f=Formula();O=defaultdict(list);I=defaultdict(list);X={}
 for S in range(1,3*q-2):
  opt={};vrs={}
  for d in range(1+(S%2==0),min(S,2*q-1)+1,2):
   signs={0}
   for s in (-1,1):
    a,b=(S+s*d)//2,(S-s*d)//2
    if 0<=a<2*q and 0<=b<q:signs.add(s)
   if len(signs)>1:opt[d]=signs
  if not opt:continue
  M=math.lcm(*opt);co={d:M//d for d in opt};ms=moduli(co,M);simplify(opt,ms,co)
  for d,signs in opt.items():
   for s in signs-{0}:
    a,b=(S+s*d)//2,(S-s*d)//2;x=f.fresh();vrs[d,s]=X[a,b]=x;O[a].append(x);I[b].append(x)
   if len(signs)==3:f.clauses.append([-vrs[d,1],-vrs[d,-1]])
  for m in ms:encode_residue(f,opt,vrs,co,m)
 Z={i:f.fresh() for i in range(q)};f.exactly_one(list(Z.values()))
 for u in range(q):f.exactly_one(I[u]);f.exactly_one([Z[u],*O[u]]);f.exactly_one([-Z[u],*O[q+u]])
 return f,X,Z

def run(q,a):
 t0=time.monotonic();f,X,Z=model(q);ct=0;status='UNKNOWN'
 with tempfile.TemporaryDirectory()as temp:
  while(rem:=a.seconds-(time.monotonic()-t0))>0:
   cnf=Path(temp)/'q.cnf';f.save(cnf)
   try:z=subprocess.run([a.solver,'-q',f'--seed={a.seed}',str(cnf)],capture_output=True,timeout=rem)
   except subprocess.TimeoutExpired:break
   if z.returncode==20:status='UNSAT';break
   assert z.returncode==10;sel={int(x)for l in z.stdout.splitlines()if l.startswith(b'v ')for x in l.split()[1:]if int(x)>0};es={e for e,x in X.items() if x in sel};s=next(u for u,x in Z.items()if x in sel);ct+=1;nxt=dict(es);seen=set();cs=[]
   for u in list(nxt):
    local={};x=u
    while x in nxt and x not in seen and x not in local:local[x]=len(local);x=nxt[x]
    if x in local:cs.append([X[y,nxt[y]]for y,k in local.items()if k>=local[x]])
    seen.update(local)
   if cs:
    for cy in cs:f.clauses.append([-x for x in cy]);continue
   else:
    cert=certify(0,q,s,[],es);status='SAT';d={'base':0,'q':q,'sink':s,'prefix':[],'period':sorted(es),'windings':cert['windings_inward'],'verification':cert}
    with open(HERE/'capped-orbits.jsonl','a') as out:print(json.dumps(d),file=out)
    break
 l=json.dumps({'q':q,'models':ct,'seconds':round(time.monotonic()-t0,2),'status':status,'arcs':len(X)});print(l,flush=True)
 with open(HERE/'one-sided-block.jsonl','a')as out:print(l,file=out)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('qs',type=int,nargs='+');p.add_argument('--seconds',type=float,default=70);p.add_argument('--seed',type=int,default=338);p.add_argument('--solver',default=os.environ.get('CADICAL')or shutil.which('cadical')or CADICAL);a=p.parse_args()
 for q in a.qs:run(q,a)

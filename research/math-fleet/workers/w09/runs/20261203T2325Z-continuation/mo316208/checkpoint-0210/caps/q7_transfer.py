"""Test the fixed S=45 quartet with the seven-strand Q bulk in its original convention."""
import argparse,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
from collections import defaultdict
from fractions import Fraction
from search_cap import HERE,candidates
from residue_sat import build
from search import CADICAL
from verify_orbit import certify
Q=[(10,-2),(-3,11),(-10,18),(25,-17),(7,5),(4,8),(3,9),(0,12)]
fixed=[(0,45),(18,27),(20,25),(24,21)]
def solve(C,a):
 base=[] if a.unrestricted or a.one_transfer else [(x+a.shift,y+a.shift) for x,y in fixed]
 if a.reverse:base=[(y,x) for x,y in base]
 B=C-25;q=8;period=[(25-x,25-y) for x,y in Q];roof=C+9;slots={(i,k) for i in range(roof+1) for k in [0,1]};frozen=set()
 for j in range(20):
  for x,y in Q:frozen.update([(C+8*j-x,0),(C+8*j-y,1)])
 req=slots-frozen;full=req.copy();consumed={s for x,y in base for s in [(x,0),(y,1)]}
 if not consumed<=req:return
 req-=consumed;fl=sum(1-2*k for u,k in req if u%2==0);sp=1 if fl%4==0 else 0;assert fl%4 in [0,1]
 if a.sink is not None:
  if (a.sink,0) not in req or a.sink%2!=sp:return
  req.remove((a.sink,0))
 ban={(y,x) for x,y in base}
 if a.even or a.one_transfer:ban|={(x,y) for x in range(roof+1) for y in range(roof+1) if (x-y)%2}
 choices=None;selectors={}
 if a.one_transfer:
  lib=[t for t in json.loads(Path(a.odd_file).read_text()) if len(t)<=a.oddk];target=fl-int(sp==0)
  choices=[es for es,f in candidates(C,[],lib,False,req) if f==target]
 t0=time.monotonic();f,keys,sinks=build(sp,a.sink is None,required=req,forbidden=ban,group_choices=choices,group_literals=selectors);status='UNKNOWN';models=0
 with tempfile.TemporaryDirectory()as tmp:
  while (rem:=a.seconds-(time.monotonic()-t0))>0:
   cnf=Path(tmp)/'q.cnf';f.save(cnf)
   try:z=subprocess.run([a.solver,'-q',f'--seed={a.seed}',str(cnf)],capture_output=True,timeout=rem)
   except subprocess.TimeoutExpired:break
   if z.returncode==20:status='UNSAT';break
   assert z.returncode==10;vals={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ')for x in l.split()[1:] if int(x)>0};extra={e for e,v in keys.items() if v in vals};exgroup=next((x for x in selectors if x in vals),None);more=selectors.get(exgroup,[]);es=set(base)|extra|set(more);sink=a.sink if a.sink is not None else next(s for s,v in sinks.items() if v in vals);models+=1;cert=certify(B,8,sink,es,period,True)
   if cert['status']=='VERIFIED':
    status='SAT';rec={'base':B,'q':q,'sink':sink,'prefix':sorted(es),'period':period,'windings':cert['windings_inward'],'verification':cert,'original_q7_C':C};
    with open(HERE/'capped-orbits.jsonl','a')as out:print(json.dumps(rec),file=out)
    (HERE/f'q7-cap-candidate-{C}.json').write_text(json.dumps({'period':8,'packet':Q,'upper':{'C':C,'edges':sorted(es),'source':None,'sink':sink},'verification':cert},indent=2)+'\n')
    break
   nxt=dict(es)
   for j in range(120):nxt.update((B+8*j+x,B+8*j+y) for x,y in period)
   seen=set();nc=0
   for start in list(nxt):
    local={};u=start
    while u in nxt and u not in local and u not in seen:local[u]=len(local);u=nxt[u]
    if u in local:
     cycle=[(x,nxt[x]) for x,k in local.items() if k>=local[u]];cut={-keys[e] for e in cycle if e in keys};
     if exgroup and any(e in more for e in cycle):cut.add(-exgroup)
     f.clauses.append(list(cut));nc+=1
    seen.update(local)
   assert nc

 row={'C':C,'sink':a.sink,'unrestricted':a.unrestricted,'quartet_shift':a.shift if not a.unrestricted and not a.one_transfer else None,'transfer_candidates':len(choices) if choices is not None else None,'quartet_reversed':a.reverse,'even_only':a.even,'seconds':round(time.monotonic()-t0,2),'models':models,'status':status};l=json.dumps(row);print(l,flush=True)
 with open(HERE/'q7-transfer.jsonl','a')as out:print(l,file=out)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--even',action='store_true');p.add_argument('--unrestricted',action='store_true');p.add_argument('--one-transfer',action='store_true');p.add_argument('--odd-file',default=str(HERE/'fullodd63.json'));p.add_argument('--oddk',type=int,default=8);p.add_argument('--shift',type=int,default=0);p.add_argument('--reverse',action='store_true');p.add_argument('--solver',default=os.environ.get('CADICAL') or shutil.which('cadical') or CADICAL);p.add_argument('--seconds',type=float,default=75);p.add_argument('--seed',type=int,default=81);p.add_argument('--sink',type=int);a=p.parse_args();
 for C in a.Cs:solve(C,a)

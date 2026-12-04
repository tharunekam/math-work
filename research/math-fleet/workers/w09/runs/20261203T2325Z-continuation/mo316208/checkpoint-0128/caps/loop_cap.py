"""Positive-first relaxed upper cap. Unused internal vertices have both degrees empty."""
import argparse,json,subprocess,tempfile,time
from collections import defaultdict
from pathlib import Path
from residue_sat import build
from search import CADICAL
from search_cap import HERE,goal,verify
from diagram_cap import blocked
from validate import validate

def run(C,h,args):
 t0=time.monotonic();req=set(goal(C,None));f,keys,sinks=build(C,True,vertex_holes=h);covers=0
 with tempfile.TemporaryDirectory() as tmp:
  cnf=Path(tmp)/'x.cnf'
  while True:
   f.save(cnf);rem=args.seconds-(time.monotonic()-t0)
   if rem<=0:status='UNKNOWN';break
   try:z=subprocess.run([CADICAL,'-q',f'--seed={args.seed}',str(cnf)],capture_output=True,timeout=rem)
   except subprocess.TimeoutExpired:status='UNKNOWN';break
   if z.returncode==20:status='UNSAT';break
   if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
   vals={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0};es={e for e,v in keys.items() if v in vals};sink=next(s for s,v in sinks.items() if v in vals);covers+=1
   cs=blocked(C,es,sink)
   if cs:
    for c in cs:f.clauses.append([-keys[e] for e in c]);continue
   holes=req-{(sink,0)}-{x for a,b in es for x in ((a,0),(b,1))};H={i for i,k in holes};assert holes=={(i,k) for i in H for k in [0,1]} and len(H)<=h
   from fractions import Fraction
   sums=defaultdict(Fraction)
   for a,b in es:sums[a+b]+=Fraction(1,a-b)
   assert not any(sums.values())
   data={'C':C,'sink':sink,'holes':sorted(H),'edges':sorted(es)}
   if not holes:
    verify(C,es,sink);data['verification']=validate(C,es,sink=sink);status='SAT';out=HERE/f'loop-candidate-{C}.json'
   else:status='PUNCTURED';out=HERE/f'loop-partial-{C}-{len(H)}.json'
   out.write_text(json.dumps(data,indent=2)+'\n');break
 row={'C':C,'vertex_hole_budget':h,'status':status,'covers':covers,'seconds':round(time.monotonic()-t0,2),'seed':args.seed};s=json.dumps(row);print(s,flush=True)
 with open(HERE/'loop-cap.jsonl','a') as out:print(s,file=out)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--holes',type=int,default=1000);p.add_argument('--seconds',type=float,default=40);p.add_argument('--seed',type=int,default=413);a=p.parse_args()
 for C in a.Cs:run(C,a.holes,a)

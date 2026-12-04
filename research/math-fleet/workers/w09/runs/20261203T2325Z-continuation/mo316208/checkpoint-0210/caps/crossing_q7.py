"""Q7 upper cap leaving interior arcs free and keeping every exterior or crossing arc fixed."""
import argparse,json,math,os,shutil,subprocess,tempfile,time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
from q7_transfer import Q
from search_cap import HERE
from search import Formula,CADICAL,moduli,simplify,encode_residue
from verify_orbit import certify

def build(B,phase,quartet):
 table={(phase-a)%8:(a,b) for a,b in Q};fixed=[];arcs={};slots=defaultdict(list);f=Formula();req={(u,k)for u in range(B+1)for k in [0,1]};debt=defaultdict(Fraction)
 for x in range(max(0,B-45),B+46):
  a,b=table[x%8];y=x+a-b
  if min(x,y)<=B<max(x,y):
   assert min(x,y)>=0;fixed.append((x,y));req.discard((x,0));req.discard((y,1));debt[x+y]+=Fraction(1,x-y)
 chosen=[] if not quartet else [(0,45),(18,27),(20,25),(24,21)]
 if any((x,0)not in req or(y,1)not in req for x,y in chosen):return None
 for x,y in chosen:req.remove((x,0));req.remove((y,1));debt[x+y]+=Fraction(1,x-y)
 for S in range(1,2*B):
  opt={}
  for d in range(1+(S%2==0),min(S,2*B-S)+1,2):
   opts={0}
   for sign in [-1,1]:
    u,v=(S+sign*d)//2,(S-sign*d)//2
    if (u,0) in req and(v,1)in req and (v,u)not in chosen:opts.add(sign)
   if len(opts)>1:opt[d]=opts
  fixedsum=debt[S]
  if not opt:
   if fixedsum:f.clauses.append([])
   continue
  M=math.lcm(fixedsum.denominator,*opt.keys());co={d:M//d for d in opt};lits={}
  if fixedsum:co[0]=int(M*fixedsum);opt[0]={0,1}
  mods=moduli({d:abs(v) for d,v in co.items()},M);simplify(opt,mods,co)
  for d,opts in opt.items():
   if d==0:
    if 1 in opts:lits[0,1]=f.fresh();f.clauses.append([lits[0,1]])
    else:f.clauses.append([])
    continue
   for s in opts-{0}:
    u,v=(S+s*d)//2,(S-s*d)//2;z=f.fresh();arcs[u,v]=lits[d,s]=z;slots[u,0].append(z);slots[v,1].append(z)
   if len(opts)==3:f.clauses.append([-lits[d,1],-lits[d,-1]])
  for m in mods:encode_residue(f,opt,lits,co,m)
 # Crossing fixed edges need not themselves be neutral, so preserve both sink parities here.
 sinks={u:f.fresh() for u,k in sorted(req)if k==0}
 for u,z in sinks.items():slots[u,0].append(z)
 f.exactly_one(list(sinks.values()))
 for sl in req:f.exactly_one(slots[sl])
 return f,arcs,sinks,chosen,table

def run(B,phase,a):
 t0=time.monotonic();built=build(B,phase,a.quartet)
 if built is None:return
 f,K,S,chosen,table=built;C=B+26+(phase-B-26)%8;P=[(25-u,25-v) for u,v in Q];base=C-25;status='UNKNOWN';ct=0;frozen=[]
 for x in range(C+16):
  u,v=table[x%8];y=x+u-v
  if max(x,y)>B and x<C-u:frozen.append((x,y))
 with tempfile.TemporaryDirectory()as temp:
  while (rem:=a.seconds-(time.monotonic()-t0))>0:
   cnf=Path(temp)/'c.cnf';f.save(cnf)
   try:z=subprocess.run([a.solver,'-q',f'--seed={a.seed}',str(cnf)],capture_output=True,timeout=rem)
   except subprocess.TimeoutExpired:break
   if z.returncode==20:status='UNSAT';break
   assert z.returncode==10;sel={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l.split()[1:]if int(x)>0};extra={e for e,v in K.items() if v in sel};sink=next(i for i,v in S.items() if v in sel);es=set(chosen)|extra|set(frozen);ct+=1;cert=certify(base,8,sink,es,P,True)
   if cert['status']=='VERIFIED':
    status='SAT';d={'period':8,'packet':Q,'upper':{'C':C,'edges':sorted(es),'sink':sink,'source':None},'verification':cert};(HERE/f'q7-cap-candidate-{C}.json').write_text(json.dumps(d,indent=2)+'\n');break
   f.clauses.append([-K[e] for e in extra])
 row={'B':B,'phase':phase,'C':C,'quartet':a.quartet,'seconds':round(time.monotonic()-t0,2),'models':ct,'status':status};s=json.dumps(row);print(s,flush=True)
 with open(HERE/'q7-crossing.jsonl','a')as out:print(s,file=out)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('B',type=int);p.add_argument('phases',nargs='+',type=int);p.add_argument('--seconds',type=float,default=75);p.add_argument('--seed',type=int,default=16);p.add_argument('--solver',default=os.environ.get('CADICAL') or shutil.which('cadical') or CADICAL);p.add_argument('--quartet',action='store_true');a=p.parse_args()
 for h in a.phases:run(a.B,h,a)

import argparse,json,subprocess,tempfile,time
from pathlib import Path
from search_cap import HERE
from residue_sat import build
from search import CADICAL
from verify_orbit import certify
p=argparse.ArgumentParser();p.add_argument('targets');p.add_argument('--index',type=int,default=0);p.add_argument('--cuts',nargs='+',type=int,required=True);p.add_argument('--seconds',type=float,default=90);a=p.parse_args();f=open(a.targets);records=[]
for l in f:
 lo,hi,n=map(int,l.split());m=lo|(hi<<64);pos=0;edges=[]
 for j in range(n):
  k,d,*pairs=map(int,next(f).split());edges.extend((u+pos,v+pos)for u,v in zip(pairs[::2],pairs[1::2]));pos+=d
 records.append((m,pos,edges))
m,q,per=records[a.index]
for L in a.cuts:
 start=time.monotonic();req={(u,k) for u in range(L) for k in [0,1]}|{(L+i//2,i%2) for i in range(m.bit_length()) if m>>i&1};fl=sum(1-2*k for u,k in req if not u%2);sp=1 if fl%4==0 else 0;assert fl%4 in (0,1);f,keys,sinks=build(sp,True,required=req);count=0;status='UNKNOWN'
 with tempfile.TemporaryDirectory()as t:
  while (rem:=a.seconds-(time.monotonic()-start))>0:
   cnf=Path(t)/'a.cnf';f.save(cnf)
   try:z=subprocess.run([CADICAL,'-q',str(cnf)],capture_output=True,timeout=rem)
   except subprocess.TimeoutExpired:break
   if z.returncode==20:status='UNSAT';break
   assert z.returncode==10;vals={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l.split()[1:] if int(x)>0};es={e for e,v in keys.items() if v in vals};sink=next(u for u,v in sinks.items()if v in vals);count+=1;v=certify(L,q,sink,es,per,True)
   if v['status']=='VERIFIED':
    status='SAT';rec={'base':L,'q':q,'sink':sink,'prefix':sorted(es),'period':per,'windings':v['windings_inward'],'verification':v};
    with open(HERE/'capped-orbits.jsonl','a')as out:print(json.dumps(rec),file=out)
    break
   f.clauses.append([-keys[e] for e in es])
 rec={'target':a.targets,'index':a.index,'cut':L,'seconds':round(time.monotonic()-start,2),'models':count,'status':status};r=json.dumps(rec);print(r,flush=True)
 with open(HERE/'target-residue.jsonl','a')as out:print(r,file=out)

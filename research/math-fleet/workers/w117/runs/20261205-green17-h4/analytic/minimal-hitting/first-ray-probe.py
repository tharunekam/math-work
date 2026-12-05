"""Check original H4 counterexample clauses in the canonical first-red/private-AP branches."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,time
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True);budget=int(sys.argv[2])
rows=[[-(a+1),-(a+d+1),-(a+2*d+1)] for d in range(1,139) for a in range(278-2*d)]
rows += [[a+t*d+1 for t in range(17)] for d in range(1,18) for a in range(278-16*d)]
assert len(rows)==21460
rows += [[-277],[-278],list(range(262,277))]+[[-(279-2*d),-(279-d)] for d in range(1,140)]
exe=os.environ.get('W117_CADICAL','/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/cadical')
cases=[(p,d) for p in range(17) for d in range(1,18) if p%d+16*d<278]
base=''.join(' '.join(map(str,r))+' 0\n' for r in rows)
names=out/('results-'+str(budget)+'.jsonl')
done=[json.loads(line) for line in names.read_text().splitlines()] if names.exists() else []
seen={(r['first'],r['d']) for r in done}
order=sorted(cases,key=lambda t:(max(t[0],16-t[0])%17,-t[1]))
for k,(p,d) in enumerate(order):
 if (p,d) in seen:continue
 start=p%d;private=[start+d*i for i in range(17)];assert p in private
 blue=sorted(set(range(p))|{i for i in private if i!=p});units=[[1+p]]+[[-1-i] for i in blue]
 formula='p cnf 278 '+str(len(rows)+len(units))+'\n'+base+''.join(str(u[0])+' 0\n' for u in units)
 temp=out/'current.cnf';temp.write_text(formula)
 tic=time.monotonic();res=subprocess.run([exe,'-c',str(budget),str(temp)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 rec={'first':p,'d':d,'start':start,'blue_assumptions':blue,'case_sha256':hashlib.sha256(formula.encode()).hexdigest(),'result':res.returncode,'seconds':round(time.monotonic()-tic,3)}
 if res.returncode==10:
  vals=[int(v) for line in res.stdout.splitlines() if line.startswith('v ') for v in line[2:].split()];ids={abs(v):v>0 for v in vals if v}
  assert all(any(ids[abs(v)]==(v>0) for v in row) for row in rows+units);rec['possible_counterexample']=[i for i in range(278) if ids[1+i]]
 with names.open('a') as dest:dest.write(json.dumps(rec,separators=(',',':'))+'\n')
 done.append(rec)
 if len(done)%10==0 or res.returncode==10:print('tested',len(done),'of',len(cases),'unsat',sum(x['result']==20 for x in done),'unknown',sum(x['result']==0 for x in done),'sat',sum(x['result']==10 for x in done),flush=True)
print('complete',len(cases),{v:sum(r['result']==v for r in done) for v in (0,10,20)},flush=True)

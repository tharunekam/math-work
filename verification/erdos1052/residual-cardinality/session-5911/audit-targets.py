import hashlib,json,os,subprocess,sys,time
from datetime import datetime,timezone
from pathlib import Path
d=Path(__file__).resolve().parent
parent=d.parent
b=parent.parent/'math-0333/lean-4.33.1-linux/bin'
paths=[d,parent/'fast',parent/'numerics/sieve']
mp=parent/'mathlib-path'
if mp.exists():paths.extend(mp.read_text().strip().split(os.pathsep))
env=dict(os.environ,PATH=str(b)+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,paths)))
for item in sys.argv[1:]:
 module,*names=item.split(',')
 where=next(x for x in [d,parent/'fast',parent/'numerics/sieve'] if (x/(module+'.olean')).exists());src=where/(module+'.lean')
 audit=d/('AuditTarget'+module+'.lean')
 audit.write_text('import '+module+'\n\n/-! Independent audit of the five-factor Euler equation. -/\n\n'+''.join('#print axioms ResidualEffectiveBound.'+n+'\n' for n in names))
 def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 record={'session':'sess-20261209-0345-5911','pinned_originals':'dea1064a4d81a67e93a474cd3e258d0a3661fb0d','module':module,'source_sha256':digest(src),'olean_sha256':digest(where/(module+'.olean')),'commands':[]}
 for cmd in [['lean','--version'],['leanchecker',module],['lean','-j1','-DwarningAsError=true',audit.name]]:
  t=time.monotonic(); now=datetime.now(timezone.utc).isoformat()
  out=subprocess.run(cmd,cwd=d,env=env,text=True,capture_output=True)
  record['commands'].append(dict(command=cmd,exit=out.returncode,started_utc=now,seconds=round(time.monotonic()-t,3),stdout=out.stdout,stderr=out.stderr))
  print(module,cmd[0],out.returncode,flush=True)
  if out.returncode: print(out.stdout,out.stderr,flush=True);sys.exit(out.returncode)
 if any(('ResidualEffectiveBound.'+n+"'") not in out.stdout for n in names):raise ValueError('missing named axiom result')
 for line in out.stdout.splitlines():
  if "depends on axioms: [" in line:
   axioms=set(line.split("depends on axioms: [",1)[1].removesuffix("]").split(', '))
   if axioms-{'Classical.choice','propext','Quot.sound'}:raise ValueError(line)
 (d/(module+'-target.json')).write_text(json.dumps(record,indent=2)+'\n')

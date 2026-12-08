from pathlib import Path
import subprocess, json, hashlib, time, os, sys, concurrent.futures
m=Path.cwd()
d=Path('../worker/research/math-fleet/workers/w9061633/').resolve()
e=Path('../evidence').resolve()
parent=(d/'candidate/reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.lean').read_text()
target=(d/'proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H4.R1.H1.lean').read_text()
prereq=target.splitlines()[0]
ns=parent.split('namespace ',1)[1].splitlines()[0]
h1=parent.split('def H1 : Prop :=',1)[1].split('/-- The original full-support family',1)[0]
assert prereq=='import '+ns.replace('OMA.R_','OMAReductions.R_')
focused='import Mathlib\n\nnamespace '+ns+'\ndef H1 : Prop :='+h1+'\nend '+ns+'\n\n'+target.split('\n',1)[1]+'\n#print axioms OMA.solution\n'
geometry=['SixConcurrency','SixCliqueAndTips','SixPetalCoordinates','OddPencilLower']
for k in geometry: (m/(k+'.lean')).write_bytes((d/'formal'/(k+'.lean')).read_bytes())
(m/'E19ExactSixArgument.lean').write_text(focused)
def one(n):
 cmd=['lean','-j1','-DElab.async=false','-DwarningAsError=true','--json','-o',n+'.olean',n+'.lean']
 start=time.monotonic()
 with (e/(n+'.stdout')).open('wb') as so,(e/(n+'.stderr')).open('wb') as se:
  try: rc=subprocess.run(cmd,stdout=so,stderr=se,timeout=3900).returncode
  except subprocess.TimeoutExpired: rc=124
 result={'name':n,'sha256':hashlib.sha256((m/(n+'.lean')).read_bytes()).hexdigest(),'command':cmd,'exit':rc,'wall_seconds':time.monotonic()-start}
 print(json.dumps(result),flush=True)
 print((e/(n+'.stdout')).read_text(errors='replace')[-15000:],(e/(n+'.stderr')).read_text(errors='replace')[-8000:],flush=True)
 (e/(n+'.json')).write_text(json.dumps(result,indent=2)+'\n')
 return rc
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool: returns=list(pool.map(one,geometry))
returns.append(one('E19ExactSixArgument'))
raise SystemExit(any(returns))

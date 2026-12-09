from datetime import datetime,timezone
from hashlib import sha256
from pathlib import Path
import json,subprocess,time,sys
r={'session':'sess-20261209-0345-5911','swarm_claim':'d46139598e6a9883e23f3e8b3af279019aa8d1ac','scope':'Exact all-positive-coefficient list theorem using the elementary integer divisor definition of primality. Independent of the registered stock checker.','sources':{p.name:sha256(p.read_bytes()).hexdigest() for p in Path('.').glob('*.lean')},'commands':[]}
for cmd in [['lean','--version'],['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','DonorCatalogElementary5911.olean','DonorCatalogElementary5911.lean'],['leanchecker','-v','DonorCatalogElementary5911'],['lean','-j1','-DwarningAsError=true','AuditDonorCatalogElementary5911.lean']]:
 start=datetime.now(timezone.utc).isoformat();t=time.monotonic();p=subprocess.run(cmd,capture_output=True,text=True);r['commands'].append({'command':cmd,'start_utc':start,'elapsed_seconds':round(time.monotonic()-t,3),'exit':p.returncode,'stdout':p.stdout,'stderr':p.stderr});print(p.returncode,cmd[0],p.stdout,p.stderr,flush=True)
 if p.returncode:sys.exit(p.returncode)
r['olean_sha256']=sha256(Path('DonorCatalogElementary5911.olean').read_bytes()).hexdigest();Path('kernel.json').write_text(json.dumps(r,indent=2)+'\n')

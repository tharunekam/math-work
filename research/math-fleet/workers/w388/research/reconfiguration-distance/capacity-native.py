from pathlib import Path
import json,subprocess,hashlib,os,time
d=Path(__file__).resolve().parent;s=d/'ReassignmentCapacity.lean';o=s.with_suffix('.olean')
l='/workspace/scratch/659b5f8257d7/lean-replay/lean-4.33.1-linux/bin/lean';e={'LEAN_PATH':str(d)+':/dev/shm/w383-full-init','LD_PRELOAD':'/dev/shm/w16-core-lib-4331/libleanshared.so'};env=dict(os.environ,**e)
cmd=[l,'-j1','-M450','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(d),'-o',str(o),str(s)]
t=time.monotonic();r=subprocess.run(cmd,env=env,cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);txt=r.stdout.decode();(d/'capacity.log').write_text(txt)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
j={'version':subprocess.check_output([l,'--version'],text=True).strip(),'source_sha256':sha(s),'object_sha256':sha(o)if r.returncode==0 else None,'env':e,'argv':cmd,'exit':r.returncode,'elapsed_seconds':round(time.monotonic()-t,3),'stdout':txt}
(d/'capacity-native.json').write_text(json.dumps(j,indent=2)+'\n');print(txt);raise SystemExit(r.returncode)

"""Compile each exact sparse-half module separately and safely resume after interruption."""
from pathlib import Path
import hashlib,json,os,subprocess,time,resource
workspace=Path(os.environ.get('GREEN17_OBJECTS','kernel-objects')).resolve()
workspace.mkdir(parents=True,exist_ok=True)
kit=os.environ.get('GREEN17_LEAN','lean')
members=['LowerRules','LowerPack','LowerLocal','LowerClass']+[f'HalfCase{i:02}' for i in range(38)]+[f'ClassPart{i:02}' for i in range(17)]+['NoSparse','EightLocal']
env=dict(os.environ,LEAN_PATH=str(workspace)+':'+str(Path.cwd()))
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for name in members:
 src=Path(name+'.lean')
 output=workspace/(name+'.olean')
 report=workspace/(name+'.json')
 s=digest(src)
 if report.exists() and output.exists():
  r=json.loads(report.read_text())
  if r['source_sha256']==s and r['exit']==0 and r['object_sha256']==digest(output):
   print(name,'resumed',flush=True)
   continue
 for attempt in range(8):
  t=time.monotonic()
  cp=subprocess.run([kit,'-j1','-DElab.async=false','-o',str(output),str(src)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
  rec={'module':name,'source_sha256':s,'exit':cp.returncode,'elapsed_seconds':round(time.monotonic()-t,3),'max_child_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'stdout':cp.stdout,'command':f'LEAN_PATH={workspace}:$PWD lean -j1 -DElab.async=false -o {output} {src}','attempt':attempt+1}
  if cp.returncode==0:rec['object_sha256']=digest(output)
  report.write_text(json.dumps(rec,indent=2)+'\n')
  print(name,cp.returncode,rec['elapsed_seconds'],cp.stdout[:240],flush=True)
  if cp.returncode!=-9:break
  time.sleep(5)
 if cp.returncode:raise SystemExit(1)
print('ALL 61 MODULES PASSED',len(members),flush=True)

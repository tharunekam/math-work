import json,os,hashlib,subprocess,time,sys,resource
from pathlib import Path
root=Path.cwd();work=root/'verification/e107-reduced-9538/session-b95b/numeric/canonical-chunks-proposal/separate';runtime=root.parent/'lean-runtime/core-4.33.1'
env=dict(os.environ,PATH=str(runtime/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(work))
result={'status':'UNVERIFIED','scope':'Independent Init-only projection with visibility-only changes and separate modules. No full H2 or stock acceptance.','checks':[]}
for name in sys.argv[1:]:
 src=work/(name+'.lean');obj=work/(name+'.olean');data=src.read_bytes()
 rec={'module':name,'source_sha256':hashlib.sha256(data).hexdigest(),'bytes':len(data),'checks':[]}
 for cmd in [[str(runtime/'bin/lean'),'--root=.','-j1','-M1800','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],[str(runtime/'bin/leanchecker'),'-v',name]]:
  t=time.monotonic()
  try:
   p=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True,timeout=140)
   row={'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout,'stderr':p.stderr,'cumulative_child_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
  except subprocess.TimeoutExpired:
   row={'command':cmd,'exit_code':None,'timeout':True,'seconds':time.monotonic()-t}
  rec['checks'].append(row)
  if row['exit_code']!=0:break
 rec['accepted']=len(rec['checks'])==2 and all(x['exit_code']==0 for x in rec['checks']) and obj.is_file() and obj.stat().st_size>0
 if obj.is_file():rec['object']={'bytes':obj.stat().st_size,'sha256':hashlib.sha256(obj.read_bytes()).hexdigest()}
 result['checks'].append(rec)
 (work/(name+'.receipt.json')).write_text(json.dumps(rec,indent=2)+'\n')
 if not rec['accepted']:break
result['all_requested_modules_accepted']=len(result['checks'])==len(sys.argv[1:]) and all(r['accepted'] for r in result['checks'])
print(json.dumps(result))

import os,subprocess,json,time,hashlib,resource
from pathlib import Path
root=Path.cwd(); work=root/"verification/e107-reduced-9538/session-b95b/numeric/fastarith-projection"; runtime=root.parent/'lean-runtime/core-4.33.1'
env=dict(os.environ,PATH=str(runtime/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(work))
data=(work/'case10-certificate.json').read_bytes()
assert len(data)==2653 and hashlib.sha256(data).hexdigest()=='9dec2bf0b2b64cc102e6f3bfec8fe48e4b2660e7fa161f9e129b67fdeacf6d45'
rec={'status':'UNVERIFIED','scope':'Explicit fixed-certificate replay for numerical case10; no canonical row equality, reconstruction equality, or full H2 proof','certificate_sha256':hashlib.sha256(data).hexdigest(),'checks':[]}
for cmd in [[str(runtime/'bin/lean'),'--root=.','-j1','-M1800','-DwarningAsError=true','-o','FixedCase10.olean','FixedCase10.lean'],[str(runtime/'bin/leanchecker'),'-v','FixedCase10']]:
 t=time.monotonic()
 try:
  p=subprocess.run(cmd,cwd=work,env=env,capture_output=True,text=True,timeout=150)
  row={'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-t,'stdout':p.stdout,'stderr':p.stderr,'cumulative_children_peak_rss_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
 except subprocess.TimeoutExpired as e:
  row={'command':cmd,'exit_code':None,'timeout':True,'seconds':time.monotonic()-t}
 rec['checks'].append(row)
 if row['exit_code']!=0:break
obj=work/'FixedCase10.olean'
rec['accepted_fixed_replay']=len(rec['checks'])==2 and all(x['exit_code']==0 for x in rec['checks']) and obj.is_file() and obj.stat().st_size>0
rec['status']='FIXED_NUMERICAL_REPLAY_ACCEPTED' if rec['accepted_fixed_replay'] else 'NOT_ACCEPTED'
rec['files']={name:{'bytes':(work/name).stat().st_size,'sha256':hashlib.sha256((work/name).read_bytes()).hexdigest()} for name in ('FixedCase10.lean','FixedCase10.olean','NumericRows.lean','NumericRows.olean','NumericCore.lean','NumericCore.olean') if (work/name).is_file()}
(work/'fixed-case10-receipt.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(rec))

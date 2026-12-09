from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
p=Path(__file__).resolve().parent
native=p.parent/'e107native10'
env=dict(os.environ,LEAN_PATH=str(p)+':'+str(native),LEAN_NUM_THREADS='1')
receipt={'session':'sess-20261209-0442-6969b4','branch_base':'eeb3655635e783c36dcdfd44907803671f8ed7e0','registered_ancestor':'9097e2f90e66d2f6244209cb1c07f7120d17ec53','sources':{},'commands':[]}
for file in ['DirectTree.lean','FirstMulti.lean','AuditDirectTree.lean']:
 receipt['sources'][file]=hashlib.sha256((p/file).read_bytes()).hexdigest()
for args in [['lean','--version'], ['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','DirectTree.olean','DirectTree.lean'], ['leanchecker','-v','DirectTree'], ['lean','-j1','-DElab.async=false','-DwarningAsError=true','-o','FirstMulti.olean','FirstMulti.lean'],['leanchecker','-v','FirstMulti'],['lean','-j1','-DwarningAsError=true','AuditDirectTree.lean']]:
 t=time.monotonic()
 r=subprocess.run([sys.executable,str(p.parent/'lean-local/run.py'),*args],env=env,cwd=p,capture_output=True,text=True)
 out=r.stdout+r.stderr
 receipt['commands'].append(dict(argv=args,exit=r.returncode,output=out,seconds=round(time.monotonic()-t,3)))
 (p/'first-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 assert r.returncode==0, out
 if args[-1]=='AuditDirectTree.lean':
  for n in ['refute','excludes_case577']:
   z=re.search(re.escape("'E107.DirectTree."+n+"' depends on axioms: [")+r'([^\]]*)\]',out)
   assert z and set(z[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
receipt['result']='accepted'
(p/'first-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')

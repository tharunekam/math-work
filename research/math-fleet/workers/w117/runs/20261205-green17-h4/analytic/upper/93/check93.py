"""Compile the authentic 93-site literal proof pages and bind every source hash."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,tarfile,time
w,res,mode=Path(sys.argv[1]),Path(sys.argv[2]),sys.argv[3];w=w.resolve();res=res.resolve();res.mkdir(exist_ok=True,parents=True);os.chdir(w)
manifest=json.loads(Path('rank93-certificate.json').read_text());leaves=manifest['leaf_modules'];shas=manifest['sha256']
assert manifest['leaf_cases']==1417 and manifest['internal']==1922 and len(leaves)==142
if mode=='prepare':order=['Ends93','Ends93Cover',leaves[0]]
elif mode=='shard':
 k=int(sys.argv[4]);order=leaves[k::8]
else:order=manifest['join_modules']+['Ends93Numbers','Upper93','Canonical93','Canonical83']
records=[];files={};env={**os.environ,'LEAN_PATH':os.environ.get('LEAN_PATH',str(w))}
for m in order:
 s=Path(m+'.lean');o=Path(m+'.olean');log=res/(m+'.log');tm=res/(m+'.time');before=hashlib.sha256(s.read_bytes()).hexdigest()
 if m in shas:assert shas[m]==before
 cmd=['lean','-j1','-DElab.async=false','-o',str(o),str(s)]
 t=time.monotonic()
 with log.open('w') as stream:q=subprocess.run(['/usr/bin/time','-f','%M','-o',str(tm),*cmd],stdout=stream,stderr=subprocess.STDOUT,env=env)
 data=log.read_text();bad=re.findall(r'^.*(?:warning:|error(?:\([^)]*\))?:|sorryAx|Lean.ofReduceBool).*$' ,data,re.M)
 h=hashlib.sha256(o.read_bytes()).hexdigest() if q.returncode==0 else None
 records.append({'module':m,'exit':q.returncode,'command':cmd,'seconds':round(time.monotonic()-t,3),'peak_kib':int(tm.read_text().splitlines()[-1]),'source':before,'object':h,'issues':bad[:10],'axioms':[l for l in data.splitlines() if 'axioms' in l]})
 (res/'checked93.json').write_text(json.dumps(records,indent=2)+'\n')
 print(m,q.returncode,records[-1]['seconds'],records[-1]['peak_kib'],flush=True)
 if q.returncode or bad:raise RuntimeError(data[-2800:])
 files[s.name]=before;files[o.name]=h
if mode=='prepare':
 for f in Path('.').glob('*.olean'):files[f.name]=hashlib.sha256(f.read_bytes()).hexdigest()
 for m in ['Cuts92','Quota92','QuotaStep','Triple92','LiteralTriple']:files[m+'.lean']=hashlib.sha256(Path(m+'.lean').read_bytes()).hexdigest()
for name in ['Ends93','Ends93Cover','Ends93Numbers','Upper93','Canonical93','Canonical83']:
 p=res/(name+'.log')
 if p.exists():print(p.read_text(),flush=True)
(res/'source-and-object93.json').write_text(json.dumps(files,indent=2)+'\n')
with tarfile.open(res/'proof93.tar.xz','w:xz',preset=2) as t:
 for n in files:t.add(n,arcname=n)

"""Compile every source-bound rank module, both original transfers and a concrete sharp witness."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,tarfile,time
work,results=map(Path,sys.argv[1:3]);width=int(sys.argv[3]);os.chdir(work);results.mkdir(exist_ok=True)
mf=Path('Rank'+str(width)+'-manifest.json');spec=json.loads(mf.read_text())
assert spec['width']==84 and spec['nodes']==618
order=['RankRows']+spec['order']+['True84','Sharp83']
entries=[];files=[]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for m in order:
 s=Path(m+'.lean');o=Path(m+'.olean');log=results/(m+'.log');tm=results/(m+'.time')
 if m in spec['sha256']:assert sha(s)==spec['sha256'][m]
 cmd=['lean','-j1','-DElab.async=false','-o',str(o),str(s)]
 t=time.monotonic()
 with log.open('w') as f:q=subprocess.run(['/usr/bin/time','-f','%M','-o',str(tm),*cmd],env={**os.environ,'LEAN_PATH':str(work)},stdout=f,stderr=subprocess.STDOUT)
 out=log.read_text()
 info={'module':m,'exit':q.returncode,'command':cmd,'elapsed':round(time.monotonic()-t,3),'peak_kib':int(tm.read_text().splitlines()[-1]),'source':sha(s),'object':sha(o) if q.returncode==0 else None,'axioms':[v for v in out.splitlines() if 'axioms' in v]}
 entries.append(info);(results/'module-receipts.json').write_text(json.dumps(entries,indent=2)+'\n');print(m,q.returncode,info['elapsed'],info['peak_kib'],flush=True)
 if q.returncode or re.search(r'warning:|error:|sorryAx|Lean.ofReduceBool',out):raise ValueError(out[-3450:])
 files += [s,o]
with tarfile.open(results/'all-rank-objects-and-sources.tar.xz','w:xz') as tar:
 for f in files+[mf]:tar.add(f,arcname=f.name)
for m in ['RankRows','Rank84Close','True84','Sharp83']:
 print((results/(m+'.log')).read_text().strip(),flush=True)

"""Use the two authenticated AP-only roots to project explicit signed rows onto the original CNF."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,time,zipfile
here=Path(__file__).resolve().parent
base=here.parents[3]
share=base.parent/'green17-chunks'
n=int(sys.argv[1]);assert n in [256,257]
mat=Path(sys.argv[2]).resolve()
mat.mkdir(parents=True,exist_ok=True)
pkg=base/'kernel-receipts'/f'centered-{n}-47528811717.zip'
sha=lambda b:hashlib.sha256(b).hexdigest()
auth={256:'6d074087fc68d4d4fbdcdde031db75dc043a22843d4da55ec7c0fb1c2d4eecd8',257:'0d321b4bd94b584535d7f3b57c880429d34c67eec9d1fe8327f2729ebe52bae5'}
assert sha(pkg.read_bytes())==auth[n]
with zipfile.ZipFile(pkg) as z:
 doc=json.loads(z.read('verified.json'));bundle=z.read('source-objects.tgz');assert sha(bundle)==doc['bundle_sha256']
 with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz') as t:
  for f,h in doc['sources_and_objects'].items():
   c=t.extractfile(f).read();assert sha(c)==h
   if f.endswith('.olean'):(mat/f).write_bytes(c)
template=list(doc['template']['normalized_seed'])
src=(base/'kernel-receipts/centered-256-objects/APWindow.lean').read_text()
assert sha(src.encode())=='c624340d36672e2f1de928fe5233a1779458a4a1c4050fce619b1c062f28a58d'==json.loads((base/'kernel-receipts/centered-256-47528811717.json').read_bytes())['source_object_sha256']['APWindow.lean']
g=src[src.index('namespace GreenAPWindow'):src.index('def templateCells')].strip()
g=g.replace('GreenAPWindow','W117Centered'+str(n)).replace('GreenAP256','GreenAP'+str(n)).replace('< 256','< '+str(n)).replace('255-','%d-'%(n-1)).replace('≤ 22','≤ '+str(279-n)).replace('278 f','279 f')
body=(here/'SignedWindow.lean.in').read_text()
for k,v in [('SIZE',n),('LAST',n-1),('OFFSET',279-n),('COUNT',280-n),('TOTAL',2*(280-n))]:body=body.replace(k,str(v))
module=f'SignedWindow{n}';out=here/(module+'.lean')
text='import APJoined\nimport OriginalBridge\nimport NegativeClause\nimport APAppend\n\n'+g+'\n\nend W117Centered'+str(n)+'\n\n'+body
(mat/(module+'.lean')).write_text(text);out.write_text(text)
actual=[base/'kernel/KernelBridge.olean',share/'verified-objects/PureCut.olean',share/'terminal/linked-eight/original/terminal/OriginalBridge.olean',share/'terminal/NegativeClause.olean']
obj={p.name:sha(p.read_bytes())for p in actual}
assert obj['KernelBridge.olean']=='1818330f7b47f09acad552fdeab9356fe8306fb8b86b42e1fae7add6e8f5555a' and obj['PureCut.olean']=='d97b12e32ef29dda4b7d7710139cefb83e500cd0fa860ea63c8bbab6bf02124e' and obj['OriginalBridge.olean']=='af612603f4c2669cd0d867b6cb03b1dd1f90bbe8eec3399d0ff87cea3b2a3ab2'
for f in actual:shutil.copyfile(f,mat/f.name)
shutil.copyfile(here/'APAppend.lean',mat/'APAppend.lean')
rows=[]
for i in range(280-n):
 for cells in [[i+x for x in template],[i+n-1-x for x in template]]:rows.append([-v-1 for v in cells if v<278])
rset={tuple(sorted(x)) for x in rows};assert len(rows)==2*(280-n)
(here/f'rows-{n}.cnf').write_text(''.join(' '.join(map(str,row))+' 0\n' for row in rows))
if os.getenv('W117_EMIT_ONLY')=='1':sys.exit(0)
fc=Path('/workspace/scratch/09373218be96/lean-audit/fc');lean=fc.parent/'installed-lean-4.33.1/bin/lean'
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[mat,fc/'.lake/build/lib/lean']+[h/'.lake/build/lib/lean'for h in sorted((fc/'.lake/packages').iterdir())])))
reports=[];version=subprocess.check_output([str(lean),'--version'],text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
with zipfile.ZipFile(share/'ap-only/cache-final-bind.zip') as cache:
 append=cache.read('APAppend.olean');assert sha(append)=='de0976117799436008a180b9afe17e983e41afe103bd94ab537caf215e93ffb3'
 (mat/'APAppend.olean').write_bytes(append);obj['APAppend.olean']=sha(append)
for name in [module]:
 cmd=[str(lean),'-Dexponentiation.threshold=512','-j1','-o',name+'.olean',name+'.lean'];log=here/(name+f'-{n}.log')
 start=time.monotonic()
 with log.open('wb')as outlog:
  proc=subprocess.Popen(cmd,cwd=mat,env=env,stdout=outlog,stderr=subprocess.STDOUT)
  _,st,ru=os.wait4(proc.pid,0);proc.returncode=os.waitstatus_to_exitcode(st)
 stdout=log.read_text();res=dict(module=name,command=cmd,exit=proc.returncode,seconds=round(time.monotonic()-start,3),peak_kib=ru.ru_maxrss,stdout=stdout,source_sha256=sha((mat/(name+'.lean')).read_bytes()))
 if proc.returncode==0:res['object_sha256']=sha((mat/(name+'.olean')).read_bytes())
 reports.append(res)
 print(name,res['exit'],res['seconds'],stdout[-1000:],flush=True)
 if proc.returncode or re.search('warning:|error:|sorryAx|ofReduceBool',stdout):sys.exit(1)
proofs=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",reports[-1]['stdout'])
assert any(k.endswith('append_eval')for k,_ in proofs) and all(set(xs.split(', '))<={'propext','Classical.choice','Quot.sound'} for _,xs in proofs)
shutil.copyfile(mat/(module+'.olean'),here/(module+'.olean'))
report=dict(input_archive_sha256=auth[n],root_source_object=doc['sources_and_objects']['APJoined.olean'],source_sha256=sha(text.encode()),original_dependencies=obj,pinned_lean=version,formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',check=reports,rows=len(rows),distinct_rows=len(rset),lengths=sorted(set(map(len,rows))),source_projection_sha256=sha((here/f'rows-{n}.cnf').read_bytes()),whole_H4_proved=False)
(here/f'checked-{n}.json').write_text(json.dumps(report,indent=2)+'\n')

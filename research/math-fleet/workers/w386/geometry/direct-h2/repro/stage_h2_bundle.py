"""Prepare the W386 H2 five-candidate checker from the original W135 gate-and-matrix workflow."""
from pathlib import Path
from hashlib import sha256
import json, shutil, subprocess
D=Path(__file__).resolve().parent
O=D/'h2-endpoints';root=D.parents[2];pin='3f0feb4485c53c87a1efa01b2f39b57bd358a0db'
wf='.github/workflows/w386-h2-endpoints.yml';prefix='research/math-fleet/workers/w386/h2-endpoints'
old=root/'new-run/signotope-siblings/H1-split/hosted';prev=old/'research/math-fleet/workers/w135/official'
dest=O/'hosted';packet=dest/prefix;official=packet/'official';official.mkdir(exist_ok=True,parents=True)
def read(p):return json.loads(p.read_bytes())
def save(p,v):p.write_text(json.dumps(v,indent=2)+'\n')
def git(*args,raw=False):
 b=subprocess.check_output(['git','-C',str(root/'upstream'),*args]);return b if raw else b.decode().strip()
anc=read(D.parent/'native/ancestors.json');pins=dict(anc)
for k in ['tools/check.sh','tools/lint.py','tools/oma_stage.lean','data/catalog.json']:
 pins[k]=git('rev-parse',pin+':'+k)
for path,v in pins.items():assert git('rev-parse',pin+':'+path)==v
formal=read(root/'new-run/w386/opt-upstream/h2-endpoints/admission-flat1/data/catalog.json')['meta']['upstreamCommit']
assert json.loads(git('show',pin+':data/catalog.json',raw=True))['meta']['upstreamCommit']==formal=='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
src=next((O/'reductions').glob('*.lean'));split=src.stem;items={}
for case,p in [('reduction',src)]+[(f'H{i}',next((O/'flat1/proofs').glob(f'*.H{i}.lean'))) for i in range(1,5)]:
 path=Path('reductions' if case=='reduction' else 'proofs')/p.name
 fp=packet/path;fp.parent.mkdir(exist_ok=True);shutil.copyfile(p,fp)
 raw=fp.read_bytes();lint=read(O/'admission-flat1'/(p.stem+'.lint.json'))
 outcome=json.loads(lint['stdout']);assert lint['exit']==0 and outcome['ok'] and outcome['errors']==[] and outcome['file']==str(path)
 h=sha256(raw).hexdigest();entry={'path':str(path),'bytes':len(raw),'sha256':h,'official_lint':outcome}
 if case!='reduction':
  tag='H2-'+['FF','FT','TF','TT'][int(case[-1])-1];a=read(O/(tag+'-source-replay.json'));b=read(O/(tag+'-cert.json'));c=read(O/'engine'/(tag+'-kernel')/'probes.json');assert a['source_sha256']==h and a['final_empty'] and a['both_new_units_actually_used'] and len(c)==9 and all(z['exit']==0 for z in c)
  entry.update({'endpoint_signs':b['endpoint_signs'],'independent_source_replay':a,'original_lrat':{'sha256':b['gzip_sha256'],'gzip_bytes':b['gzip_bytes'],'uncompressed_sha256':b['ascii_sha256']},'pinned_lean_probe_exits':[(i['name'],i['exit'],i['seconds']) for i in c]})
 else:entry['arity']=4
 assert len(raw)<=524288;items[case]=entry
assert not git('ls-tree',pin,'--',*[v['path'] for v in items.values()])
assert not git('ls-tree','-r','--name-only',pin,'--','proofs/'+split.removesuffix('.R1')+'.lean')
save(official/'inputs.json',{'canonical':pin,'canonical_blobs':pins,'items':items,'status':'Independent exact-source replay and local pinned kernel probes passed; hosted official verification requested.'})
s=(prev/'stage.py').read_text().replace('W135','W386 H2');(official/'stage.py').write_text(s)
w=(old/'.github/workflows/w135-official.yml').read_text()
a=w.index('            /reductions/');b=w.index('      - name: Obtain pinned',a)
w=w.replace(w[a:b],''.join('            /'+s+'\n' for s in anc))
w=w.replace('research/math-fleet/workers/w135',prefix).replace('w135-official.yml','w386-h2-endpoints.yml').replace('w135-h1-complete-official','w386-h2-endpoints-official').replace('research/math-fleet/w135','research/math-fleet/w386').replace('w135','w386-h2').replace('seven accepted','six accepted').replace('Official Lean checks for the complete W135 H1 bundle','W386 H2 four endpoint cases and exhaustive reduction').replace('ea53d937f249c08153c7a090d0104e71ca00c4a7',pin)
# Preserve the original check.sh time budget and record per-case time/memory for future diagnosis.
w=w.replace('timeout -k 20 6800 docker run', '/usr/bin/time -v -o result/docker-resources.txt timeout -k 20 6800 docker run')
wfout=dest/wf;wfout.parent.mkdir(exist_ok=True,parents=True);wfout.write_text(w)
assert w.count('needs: reduction')==1 and w.count('/'+list(anc)[-1])==2 and 'w135' not in w.lower()
files=sorted(p for p in dest.rglob('*') if p.is_file())
assert len(files)==8
save(O/'hosted-paths.json',[{'path':str(p.relative_to(dest)),'bytes':p.stat().st_size,'sha256':sha256(p.read_bytes()).hexdigest(),'blob':subprocess.check_output(['git','hash-object',str(p)]).decode().strip()} for p in files])
print('prepared',len(files),'files on',pin,'gate',split,'sum bytes',sum(p.stat().st_size for p in files))


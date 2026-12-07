"""Verify large original historical H4 certificates through independently compiled cut modules."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,tempfile,zipfile
root=Path(sys.argv[1]).resolve();id=int(sys.argv[2]);assert 0 <= id < 2191
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800'
hist=root/'full-kernel-partition/strongest/historical-six'
shared=source.parent/'regional-first-four'
mode=sys.argv[3];lane=int(sys.argv[4]) if mode=='cuts' else None
packet=Path('submitted/research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/small-original-kernels/combined-2068/case178/chosen-162').resolve()
assert id==178
prefix='CanonicalCase178Choice162'
expected_guard=[262,249,230,-166,171,-204,201,-150,-222,-168,-228,-144,-132,-192,-138,162]
raw_digest='6cbc3b1ab8a0ceee2d932ad06bf914208734825301f92d2425bb5f643562ed09'
expected_words=4038561
formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()

import time
from concurrent.futures import ThreadPoolExecutor
assert sha((source/'emit_signed.py').read_bytes())=='3a1c278a17c78e1085651ec54510aa3553b50ac984150fd8ce9ba797f5a92cd3'
run=int(os.environ['GITHUB_RUN_ID']);head=os.environ['GITHUB_SHA'];shards=8
if mode=='base':
 meta=json.loads((packet/'verified.json').read_bytes())
 assert meta['proper_red']==162 and meta['guard']==expected_guard and not meta['whole_historical_178'] and not meta['whole_H4']
 assert meta['raw_sha256']==raw_digest and meta['original_words']==expected_words
 fragments=[]
 for part in meta['parts']:
  payload=(packet/part['name']).read_bytes()
  assert git(payload)==part['git'] and sha(payload)==part['sha256'] and len(payload)==part['bytes']
  fragments.append(payload)
 packed=b''.join(fragments);assert sha(packed)==meta['gzip_sha256'];raw=gzip.decompress(packed)
 assert sha(raw)==raw_digest and len(raw)==2*expected_words
 roster=shared/'canonical-roster.json';assert sha(roster.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
 formula=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve()
 assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
 checked=subprocess.check_output([sys.executable,str(packet/'verify-source-choice.py'),str(packet),str(formula)],text=True)
 (out/'independent-ap-replay.json').write_text(checked);obs=json.loads(checked)
 assert not obs['open'] and obs['nodes']==expected_words and obs['conflicts']==1252059
 chosen=[id];records={id:dict(canonical_id=id,component='Choice162',guard=expected_guard,source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',source_checked=True,compressed_sha256=sha(packed),original_ordinal_sha256=sha(raw),original_proof=obs,formula_sha256=sha(formula.read_bytes()))};binaries={id:packed}
 base=root/'kernel-receipts/historical6-rTTTTT-47501172084.zip';assert sha(base.read_bytes())=='0ec64d58468eca14e5fb1cfb34ba8376f96062de09f615bf9533a695ea2a1358'
 with zipfile.ZipFile(base)as z:
  hs={n:h for h,n in (l.split()for l in z.read('sources.sha256').decode().splitlines())}
  with tarfile.open(fileobj=io.BytesIO(z.read('kernel-source.tar.gz')),mode='r:gz')as t:
   for name in ['KernelBridge','ResidualCases']:
    f=name+'.lean';b=t.extractfile(f).read();assert sha(b)==hs[f];(formal/f).write_bytes(b)
 for nm,src,digest in [('CaseTree',hist/'CaseTree.lean','076515e97807e4096ee64b1d327701cab92ebe57'),('HistoricalCover',hist/'HistoricalCover.lean','858730a9e0d947ca88c10b054d97980925d7640e'),('SignedOfCut',hist/'shared-25-prefix/signed-ap-kernel/SignedOfCut.lean','6f86e8c65790adc0ffac3b4da3a3f846366b8c7e')]:
  b=src.read_bytes();assert git(b)==digest;(formal/(nm+'.lean')).write_bytes(b)
 with zipfile.ZipFile(root/'full-kernel-partition/strongest/hitting/six-direct/case3/lean-sources.zip')as z:
  md=json.loads(z.read('verified-inputs.json'))
  for nm in ['PureCut','OriginalBridge']:
   b=z.read(nm+'.lean');assert sha(b)==md['source_sha256'][nm];(formal/(nm+'.lean')).write_bytes(b)
 mods=['KernelBridge','ResidualCases','PureCut','OriginalBridge','SignedOfCut','CaseTree','HistoricalCover']
 for j in chosen:
  with tempfile.TemporaryDirectory()as td:
   tmp=Path(td);(tmp/'guard.json').write_text(json.dumps(records[j]));(tmp/'proof.gz').write_bytes(binaries[j])
   subprocess.run([sys.executable,str(source/'kernel_case.py'),str(tmp/'guard.json'),str(tmp/'proof.gz'),str(formal)],check=True)
  m=json.loads((formal/f'{prefix}-sources.json').read_text());assert m['canonical_id']==j and m['true_AP_words']==records[j]['original_proof']['nodes']
  for nm in m['modules']:assert sha((formal/(nm+'.lean')).read_bytes())==m['source_sha256'][nm]
  mods+=m['modules'];shutil.copyfile(formal/f'{prefix}-sources.json',out/f'{prefix}-sources.json')

 source_map={n:sha((formal/(n+'.lean')).read_bytes()) for n in mods}
 base_doc=dict(canonical=id,guard=records[id]['guard'],raw_sha256=raw_digest,words=expected_words,proper_red=162,whole_canonical_178_proved=False,full_source_map=source_map,
     ordered_modules=mods,formula=sha(formula.read_bytes()),roster=sha(roster.read_bytes()),independent_replay=obs)
else:
 base_doc=None
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
form=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();mathlib=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert form=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and mathlib=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());observed={};elapsed=[];proved=[]

def fetch_asset(name):
 api='repos/tharunekam/math-work/actions'
 assets=json.loads(subprocess.check_output(['gh','api',api+'/runs/'+str(run)+'/artifacts?per_page=100']))['artifacts']
 match=[x for x in assets if x['name']==name];assert len(match)==1,name
 a=match[0];u=api+'/artifacts/'+str(a['id'])
 meta=json.loads(subprocess.check_output(['gh','api',u]))
 assert meta['workflow_run']['id']==run and meta['workflow_run']['head_sha']==head
 for retry in range(3):
  p=subprocess.run(['gh','api',u+'/zip'],capture_output=True)
  if p.returncode==0:break
  time.sleep(2**retry)
 p.check_returncode();b=p.stdout;assert len(b)==a['size_in_bytes'] and 'sha256:'+sha(b)==a['digest']==meta['digest']
 with zipfile.ZipFile(io.BytesIO(b))as zip:
  doc=json.loads(zip.read('verified.json'));assert doc['run']==run and doc['head']==head and doc['canonical']==id
  archive=zip.read('source-objects.tgz');assert sha(archive)==doc['archive_sha256']
  with tarfile.open(fileobj=io.BytesIO(archive),mode='r:gz') as t:
   entries={x.name for x in t if x.isfile()};assert entries==set(doc['files'])
   for nm,digest in doc['files'].items():
    assert Path(nm).name==nm and nm.endswith(('.lean','.olean'))
    b=t.extractfile(nm).read();assert sha(b)==digest;dest=formal/nm
    if dest.exists():assert sha(dest.read_bytes())==digest
    else:dest.write_bytes(b)
  return doc,dict(id=a['id'],name=name,digest=a['digest'])
inputs=[]
if mode!='base':
 doc,asset=fetch_asset('W117-choice162-'+str(id)+'-base');inputs.append(asset);assert doc['mode']=='base'
 base_doc=doc['origin']
 assert base_doc['raw_sha256']==raw_digest and base_doc['words']==expected_words
 assert base_doc['guard']==expected_guard and base_doc['proper_red']==162 and not base_doc['whole_canonical_178_proved']
 assert base_doc['formula']=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729' and base_doc['roster']=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
order=base_doc['ordered_modules'];sources=base_doc['full_source_map']
for n,h in sources.items():assert sha((formal/(n+'.lean')).read_bytes())==h
cut_pattern=re.compile(prefix+r'Cuts(\d+)$')
cuts=[n for n in order if cut_pattern.fullmatch(n)]
assert len(cuts)>1000
first=order[:order.index(cuts[0])];last=order[order.index(cuts[-1])+1:]
assert first+cuts+last==order
if mode=='base': to_compile=first
elif mode=='cuts': to_compile=cuts[lane::shards]
elif mode=='join':
 for k in range(shards):
  sub,asset=fetch_asset('W117-choice162-'+str(id)+'-cuts-'+str(k));inputs.append(asset)
  assert sub['mode']=='cuts' and sub['lane']==k and sub['compiled']==cuts[k::shards]
  assert set(sub['files'])=={n+'.olean' for n in cuts[k::shards]}
 to_compile=last
else:raise ValueError(mode)
def compile_one(nm):
 cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',nm+'.olean',nm+'.lean']; timer=out/(nm+'.time')
 p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True)
 stdout=p.stdout+p.stderr;(out/(nm+'.log')).write_text(stdout)
 if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',stdout):raise RuntimeError((nm,p.returncode,stdout[-2900:]))
 return dict(module=nm,command=cmd,exit=0,stdout=stdout,time=timer.read_text().strip())
if mode=='cuts':
 with ThreadPoolExecutor(max_workers=2)as workers: steps=list(workers.map(compile_one,to_compile))
else:steps=[compile_one(n)for n in to_compile]
if mode=='join':
 final=steps[-1];assert final['module']==prefix+'Original'
 pairs=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",final['stdout'])
 assert any(t=='GreenHitting.'+prefix+'.signedOriginal' for t,a in pairs)
 assert all(set(a.split(', '))<={'propext','Classical.choice','Quot.sound'}for _,a in pairs)
files={}
if mode=='base':
 for n in order:files[n+'.lean']=sources[n]
for n in (order if mode=='join' else to_compile):files[n+'.olean']=sha((formal/(n+'.olean')).read_bytes())
if mode=='join':
 for n in order:files[n+'.lean']=sources[n]
(out/'steps.json').write_text(json.dumps(steps,indent=2)+'\n')
archive=out/'source-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4)as t:
 for n in files:t.add(formal/n,arcname=n)
doc=dict(head=head,run=run,canonical=id,mode=mode,lane=lane,compiled=to_compile,files=files,origin=base_doc,
    archive_sha256=sha(archive.read_bytes()),authenticated_inputs=inputs,formal=form,mathlib=mathlib,lean=lean,whole_canonical_178_proved=False,proper_red=162,whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(doc,indent=2)+'\n')
print('CHECKED',id,mode,'sources',len(order),'compiled',len(to_compile),'words',base_doc['words'],flush=True)

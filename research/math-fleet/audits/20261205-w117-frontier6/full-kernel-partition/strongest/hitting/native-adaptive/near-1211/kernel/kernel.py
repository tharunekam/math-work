"""Build ordinary Lean proofs for a source-bound set of canonical guards against the inherited CNF."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,tempfile,zipfile
root=Path(sys.argv[1]).resolve();id=int(sys.argv[2]);assert id==1212
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800'
hist=root/'full-kernel-partition/strongest/historical-six'
shared=source.parent/'regional-first-four'
packet=Path(sys.argv[3]).resolve() if len(sys.argv)>3 else shared
formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
plan=json.loads((packet/'direct.json').read_bytes());meta=next(x for x in plan if x['id']==id)
raw=b''.join((packet/n).read_bytes()for n in meta['raw_parts'])
replay_file=out/meta['file'];replay_file.write_bytes(raw)
assert sha(raw)==meta['sha256']and git(raw)==meta['git']and len(raw)==meta['bytes']==2*meta['nodes']
roster=shared/'canonical-roster.json';assert sha(roster.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
formula=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf').resolve();assert sha(formula.read_bytes())=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
historical=json.loads(roster.read_bytes());guard=meta['source_guard'];scope=[i for i,g in enumerate(historical)if g[:len(guard)]==guard]
assert scope==meta['strict_prefix_cases']==[1211,1212,1213]
explicit=out/'explicit-prefix.json';explicit.write_text(json.dumps([guard]))
checked=subprocess.check_output(['node',str(shared/'check.cjs'),str(formula),str(explicit),'0',str(replay_file)],text=True);(out/'independent-ap-replay.json').write_text(checked)
obs=json.loads(checked);assert obs['nodes']==meta['nodes'] and all(obs[k]==v for k,v in meta['replay'].items())
packed=gzip.compress(raw,6,mtime=0);chosen=[id];known={'source_roster_sha256':sha(roster.read_bytes())}
records={id:dict(canonical_id=id,guard=guard,source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',source_checked=True,compressed_sha256=sha(packed),original_ordinal_sha256=sha(raw),original_proof=obs,formula_sha256=sha(formula.read_bytes()))};binaries={id:packed}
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
 m=json.loads((formal/f'CanonicalCase{j}-sources.json').read_text());assert m['canonical_id']==j and m['true_AP_words']==records[j]['original_proof']['nodes']
 for nm in m['modules']:assert sha((formal/(nm+'.lean')).read_bytes())==m['source_sha256'][nm]
 mods+=m['modules'];shutil.copyfile(formal/f'CanonicalCase{j}-sources.json',out/f'CanonicalCase{j}-sources.json')
projection='Prefix1211To1213';shutil.copyfile(packet/(projection+'.lean'),formal/(projection+'.lean'));mods.append(projection)
lean=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip()
assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in lean
form=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();mathlib=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert form=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and mathlib=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());observed={};elapsed=[];proved=[]
for nm in mods:
 c=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',nm+'.olean',nm+'.lean'];resource=out/(nm+'.time');print('Checking '+nm,flush=True)
 p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(resource),*c],cwd=formal,env=env,capture_output=True,text=True);s=p.stdout+p.stderr;(out/(nm+'.log')).write_text(s)
 rec=dict(module=nm,command=c,exit=p.returncode,time=resource.read_text().strip(),stdout=s)
 with (out/'steps.jsonl').open('a')as f:f.write(json.dumps(rec)+'\n')
 if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',s):raise RuntimeError((nm,p.returncode,s[-2500:]))
 if nm=='Prefix1211To1213':
  names=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",s)
  assert {k.split('.')[-1]for k,_ in names}=={'prefix1211','prefix1213'} and all(set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'}for _,ax in names)
 if re.fullmatch(r'CanonicalCase\d+Original',nm):
  j=int(re.search(r'\d+',nm).group())
  pairs=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",s)
  assert any(k=='GreenHitting.CanonicalCase'+str(j)+'.canonical' for k,_ in pairs) and all(set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'}for _,ax in pairs)
  proved.append(j)
 for ext in ['lean','olean']:
  f=formal/(nm+'.'+ext);observed[f.name]=sha(f.read_bytes())
assert set(proved)==set(chosen)
bundle=out/'sources-and-objects.tgz'
with tarfile.open(bundle,'w:gz',compresslevel=5)as t:
 for f in observed:t.add(formal/f,arcname=f)
doc=dict(head=os.environ['GITHUB_SHA'],formal=form,mathlib=mathlib,lean=lean,archive_sha256=sha(bundle.read_bytes()),scope_file=meta['file'],assignment=id,canonical_guard_ids=scope,source_prefix=guard,roster_sha256=known['source_roster_sha256'],root_formula_sha256=records[chosen[0]]['formula_sha256'],raw_ordinals={str(i):records[i]['original_ordinal_sha256']for i in chosen},words=meta['nodes'],modules=mods,source_object_sha256=observed,whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(doc,indent=2)+'\n')
print('Genuine original signed kernel exclusions',proved,flush=True)

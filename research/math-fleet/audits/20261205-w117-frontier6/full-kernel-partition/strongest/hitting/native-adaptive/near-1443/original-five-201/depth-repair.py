"""Compile the three original AP witnesses and their unconditional global five-red conclusion."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,tempfile,zipfile
root=Path(sys.argv[1]).resolve();formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800';hist=root/'full-kernel-partition/strongest/historical-six';shared=source.parent/'regional-first-four';packet=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
assert sha((source/'emit_signed.py').read_bytes())=='3a1c278a17c78e1085651ec54510aa3553b50ac984150fd8ce9ba797f5a92cd3'
original=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual').resolve()
formula=original/'inputs/formula.cnf';roster=shared/'canonical-roster.json'
plan=json.loads((packet/'results.json').read_bytes())
assert plan['resolution']['all_red']==[201,222,225,229,259] and plan['resolution']['trigger_red']==[186,276]
assert sha(formula.read_bytes())==plan['original_formula_sha256']=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'
roster_hash=sha(roster.read_bytes());assert roster_hash=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612'
ind=subprocess.check_output(['node',str(packet.parent/'audit-trials.cjs'),str(packet)],text=True)
(out/'original-replay.log').write_text(ind);print(ind,flush=True)
pack=b''.join((packet/p['name']).read_bytes()for p in plan['parts']);assert sha(pack)==plan['pack_sha256']
sources={t['tag']:t for t in plan['trials']}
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

sparse=(original/'sparse/SparseCore.lean').read_bytes();assert git(sparse)=='94666ac0de86f0ab4f2d7792bf06d1576c9db661';(formal/'SparseCore.lean').write_bytes(sparse)
shutil.copyfile(packet/'OriginalFive.lean',formal/'OriginalFive.lean')
mods=['KernelBridge','ResidualCases','SparseCore','PureCut','OriginalBridge','SignedOfCut','CaseTree','HistoricalCover']
words=0
choices=[186,276,1]; children=plan['resolution']['children']; assert len(children)==len(choices)
for red,tag in zip(choices,children):
    v=sources[tag];prefix='CanonicalCase1443Choice'+str(red)
    raw=pack[v['byte_offset']:v['byte_offset']+v['bytes']]
    assert sha(raw)==v['sha256'] and len(raw)==2*v['audit']['nodes'];words+=v['audit']['nodes']
    packed=gzip.compress(raw,6,mtime=0)
    rec=dict(canonical_id=1443,component='Choice'+str(red),guard=v['guard'],source_checked=True,
             source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',
             original_ordinal_sha256=sha(raw),compressed_sha256=sha(packed),original_proof=dict(nodes=v['audit']['nodes']))
    with tempfile.TemporaryDirectory() as directory:
        t=Path(directory);(t/'guard.json').write_text(json.dumps(rec));(t/'proof.gz').write_bytes(packed)
        subprocess.run([sys.executable,str(source/'kernel_case.py'),str(t/'guard.json'),str(t/'proof.gz'),str(formal)],check=True)
    manifest=json.loads((formal/(prefix+'-sources.json')).read_bytes())
    assert manifest['true_AP_words']==v['audit']['nodes']
    for n in manifest['modules']:assert sha((formal/(n+'.lean')).read_bytes())==manifest['source_sha256'][n]
    mods.extend(manifest['modules']);shutil.copyfile(formal/(prefix+'-sources.json'),out/(prefix+'-sources.json'))
assert words==2103895 and len(set(mods))==len(mods);mods.append('OriginalFive')
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}
from concurrent.futures import ThreadPoolExecutor
from itertools import groupby
def compile_one(n):
    cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];timer=out/(n+'.time');print('Checking '+n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True);log=p.stdout+p.stderr;(out/(n+'.log')).write_text(log)
    record=dict(module=n,command=cmd,exit=p.returncode,stdout=log,time=timer.read_text().strip())
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-3000:]))
    return record,log
def independent_group(n):
    match=re.fullmatch(r'(CanonicalCase1443Choice\d+(?:Cuts|States))\d+',n)
    return match[1] if match else n
for group,names in groupby(mods,key=independent_group):
 names=list(names)
 with ThreadPoolExecutor(max_workers=min(2,len(names)))as pool:
  for n,(record,log) in zip(names,pool.map(compile_one,names)):
     with (out/'steps.jsonl').open('a')as f:f.write(json.dumps(record)+'\n')
     for declaration in log.splitlines():
         if " depends on axioms: [" in declaration:
             name,_,axioms=declaration.partition(" depends on axioms: [")
             assert axioms.endswith(']');axioms=axioms[:-1];name=name.strip().strip("'")
             assert set(axioms.split(', '))<={'propext','Classical.choice','Quot.sound'};decls[name]=axioms
         elif declaration.endswith(' does not depend on any axioms'):
             name=declaration.removesuffix(' does not depend on any axioms').strip().strip("'");decls[name]=''
     for ext in ['lean','olean']:
         file=formal/(n+'.'+ext);objects[file.name]=sha(file.read_bytes())
expected=['Green17Bridge.OriginalFive201.excludesFive']+['GreenHitting.CanonicalCase1443Choice'+str(i)+'.signedOriginal' for i in choices]
assert all(n in decls for n in expected),(expected,decls)
archive=out/'all-sources-and-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4) as tar:
    for f in objects:tar.add(formal/f,arcname=f)
receipt=dict(head=os.environ['GITHUB_SHA'],formal=fc,mathlib=ml,lean=version,roster_sha256=roster_hash,original_sha256=plan['original_formula_sha256'],raw_inputs={tag:sources[tag]['sha256']for tag in children},words=words,modules=len(mods),source_object_sha256=objects,decls={n:decls[n] for n in expected},archive_sha256=sha(archive.read_bytes()),whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(receipt,indent=2)+'\n');print('VERIFIED unconditional five-red source exclusion',len(mods),words,flush=True)

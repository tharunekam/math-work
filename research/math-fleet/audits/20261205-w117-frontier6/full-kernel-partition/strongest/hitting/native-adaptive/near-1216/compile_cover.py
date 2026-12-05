"""Compile four original signed arithmetic-progression witnesses and their unconditional 1216 join."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,tempfile,zipfile
root=Path(sys.argv[1]).resolve();formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800';hist=root/'full-kernel-partition/strongest/historical-six';shared=source.parent/'regional-first-four';packet=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
original=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual').resolve()
formula=original/'inputs/formula.cnf';roster=shared/'canonical-roster.json';plan=json.loads((packet/'source-cover.json').read_bytes());assert plan['canonical_id']==1216
assert sha(formula.read_bytes())==plan['original_sha256'] and sha(roster.read_bytes())==plan['roster_sha256']
ind=subprocess.check_output(['node',str(packet.parent/'verify_sourced_cover.cjs'),str(formula),str(roster),str(packet/'source-cover.json')],text=True);(out/'original-replay.log').write_text(ind);print(ind,flush=True)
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
for n,p in [('Cover1216',packet/'Cover1216.lean'),('Original1216',packet/'Original1216.lean'),('Prefix55',packet.parent/'prefix-1159-1213/Prefix55.lean')]:shutil.copyfile(p,formal/(n+'.lean'))
mods=['KernelBridge','ResidualCases','SparseCore','PureCut','OriginalBridge','SignedOfCut','CaseTree','HistoricalCover','Cover1216','Prefix55']
words=0
for v in plan['certificates']:
    red=v['red'];suffix='Choice'+str(red);prefix='CanonicalCase1216'+suffix
    raw=b''.join((packet/p).read_bytes()for p in v['parts']);assert sha(raw)==v['sha256'] and len(raw)==2*v['replay']['nodes'];words+=v['replay']['nodes']
    packed=gzip.compress(raw,6,mtime=0)
    rec=dict(canonical_id=1216,component=suffix,guard=v['guard'],source_checked=True,source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',original_ordinal_sha256=sha(raw),compressed_sha256=sha(packed),original_proof=dict(nodes=v['replay']['nodes']))
    with tempfile.TemporaryDirectory() as path:
        p=Path(path);(p/'guard.json').write_text(json.dumps(rec));(p/'proof.gz').write_bytes(packed)
        subprocess.run([sys.executable,str(source/'kernel_case.py'),str(p/'guard.json'),str(p/'proof.gz'),str(formal)],check=True)
    manifest=json.loads((formal/(prefix+'-sources.json')).read_bytes());assert manifest['true_AP_words']==v['replay']['nodes']
    for n in manifest['modules']:assert sha((formal/(n+'.lean')).read_bytes())==manifest['source_sha256'][n]
    mods.extend(manifest['modules']);shutil.copyfile(formal/(prefix+'-sources.json'),out/(prefix+'-sources.json'))
assert words==1729126 and len(set(mods))==len(mods);mods.append('Original1216')
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}
for n in mods:
    cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];timer=out/(n+'.time');print('Checking '+n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True);log=p.stdout+p.stderr;(out/(n+'.log')).write_text(log)
    record=dict(module=n,command=cmd,exit=p.returncode,stdout=log,time=timer.read_text().strip())
    with (out/'steps.jsonl').open('a')as f:f.write(json.dumps(record)+'\n')
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-3000:]))
    for declaration in log.splitlines():
        if " depends on axioms: [" in declaration:
            name,_,axioms=declaration.partition(" depends on axioms: [")
            assert axioms.endswith(']');axioms=axioms[:-1];name=name.strip().strip("'")
            assert set(axioms.split(', '))<={'propext','Classical.choice','Quot.sound'};decls[name]=axioms
        elif declaration.endswith(' does not depend on any axioms'):
            name=declaration.removesuffix(' does not depend on any axioms').strip().strip("'");decls[name]=''
    for ext in ['lean','olean']:
        file=formal/(n+'.'+ext);objects[file.name]=sha(file.read_bytes())
expected=['Green17Bridge.Cover1216.original_wider','Green17Bridge.Cover1216.original_canonical','Green17Bridge.Prefix1159To1213.join']+['GreenHitting.CanonicalCase1216Choice'+str(i)+'.signedOriginal' for i in plan['positive_alternatives']]
assert all(n in decls for n in expected),(expected,decls)
archive=out/'all-sources-and-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4) as tar:
    for f in objects:tar.add(formal/f,arcname=f)
receipt=dict(head=os.environ['GITHUB_SHA'],formal=fc,mathlib=ml,lean=version,roster_sha256=plan['roster_sha256'],original_sha256=plan['original_sha256'],raw_inputs={str(q['red']):q['sha256']for q in plan['certificates']},words=words,modules=len(mods),source_object_sha256=objects,decls={n:decls[n] for n in expected},archive_sha256=sha(archive.read_bytes()),whole_H4_proved=False)
(out/'verified.json').write_text(json.dumps(receipt,indent=2)+'\n');print('VERIFIED widened and canonical 1216, and the structural 55-terminal join',len(mods),words,flush=True)

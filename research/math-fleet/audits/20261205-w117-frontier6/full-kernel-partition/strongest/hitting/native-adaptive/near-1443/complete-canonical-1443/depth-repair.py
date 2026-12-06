"""Compile one checked original 1443 component; in the join step link all ten on the exact canonical guard."""
from pathlib import Path
import gzip,hashlib,io,json,os,re,shutil,subprocess,sys,tarfile,tempfile,zipfile
root=Path(sys.argv[1]).resolve();formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800';hist=root/'full-kernel-partition/strongest/historical-six';shared=source.parent/'regional-first-four';packet=Path(__file__).resolve().parent
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
original=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual').resolve()
mode=sys.argv[2];formula=original/'inputs/formula.cnf';roster=shared/'canonical-roster.json'
plan=json.loads((packet/'case-plan.json').read_bytes());assert plan['canonical_id']==1443 and sha(formula.read_bytes())==plan['formula_sha256'] and sha(roster.read_bytes())==plan['roster_sha256']
assert sha((source/'emit_signed.py').read_bytes())=='3a1c278a17c78e1085651ec54510aa3553b50ac984150fd8ce9ba797f5a92cd3'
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
shutil.copyfile(packet/'Cover1443.lean',formal/'Cover1443.lean')
mods=['KernelBridge','ResidualCases','SparseCore','PureCut','OriginalBridge','SignedOfCut','CaseTree','HistoricalCover','Cover1443']
if mode=='leaf':
    component=int(sys.argv[3]);v=next(x for x in plan['roots'] if x['component']==component)
    native=Path('native').resolve()
    result=subprocess.run(['node',str(packet/'verify-source.cjs'),str(packet.parent),str(roster),str(formula),str(native),str(component)],text=True,check=True,capture_output=True)
    (out/'independent-original.log').write_text(result.stdout);print(result.stdout,flush=True)
    record=json.loads((native/f'{component}.json').read_bytes());packed=(native/f'{component}.u16.gz').read_bytes();raw=gzip.decompress(packed)
    assert record['sha256']==v['raw_sha256']==sha(raw) and len(raw)==2*v['nodes'] and record['guard']==v['source_guard']
    rec=dict(canonical_id=1443,component='Choice'+str(component),guard=record['guard'],source_checked=True,source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',original_ordinal_sha256=sha(raw),compressed_sha256=sha(packed),original_proof=dict(nodes=v['nodes']))
    prefix='CanonicalCase1443Choice'+str(component)
    with tempfile.TemporaryDirectory() as loc:
        d=Path(loc);(d/'guard').write_text(json.dumps(rec));(d/'tape.gz').write_bytes(packed)
        subprocess.run([sys.executable,str(source/'kernel_case.py'),str(d/'guard'),str(d/'tape.gz'),str(formal)],check=True)
    manifest=json.loads((formal/(prefix+'-sources.json')).read_bytes());assert manifest['true_AP_words']==v['nodes']
    for k in manifest['modules']:assert sha((formal/(k+'.lean')).read_bytes())==manifest['source_sha256'][k]
    mods+=manifest['modules'];shutil.copyfile(formal/(prefix+'-sources.json'),out/(prefix+'-sources.json'))
    expected=['GreenHitting.'+prefix+'.signedOriginal','Green17Bridge.Cover1443.finalNegative']
elif mode=='join':
    rows=json.loads(subprocess.check_output(['gh','api','repos/tharunekam/math-work/actions/runs/'+os.environ['GITHUB_RUN_ID']+'/artifacts?per_page=100']))
    byname={a['name']:a for a in rows['artifacts']};observed={};assets=[]
    retained=json.loads('''{"138":{"id":15968679881,"digest":"sha256:996ddc56db1d201f0db0165d03862c441798119392d9312e6830f5bd2a75b2a8","head":"c38a7ad8c9b35ee8999b592aec87920959978850","run":47574866097},"156":{"id":15969217460,"digest":"sha256:095189dffc889337894986004a38e5cea3c8a55323fbc24fe60d828861a5071d","head":"c38a7ad8c9b35ee8999b592aec87920959978850","run":47574866097},"192":{"id":15968056511,"digest":"sha256:60037107f913515d1745939b3e857a6eaacde8584cda2ef0dc19331fbb8f065d","head":"c38a7ad8c9b35ee8999b592aec87920959978850","run":47574866097},"210":{"id":15968325641,"digest":"sha256:7ea3b2a85cfa86f5174513387bef2025e349be08d8639c078f9371f35a2d32c8","head":"c38a7ad8c9b35ee8999b592aec87920959978850","run":47574866097},"255":{"id":15968652409,"digest":"sha256:ece95b595dabb82a74f61cbe4e426d599d3afeb80c6b2e22c094fa75456a64c4","head":"c38a7ad8c9b35ee8999b592aec87920959978850","run":47574866097},"2011":{"id":15967937856,"digest":"sha256:60aa4b30e4dd9a56380301489b336540faf32ad521a08f31131f162b460be2b1","head":"c38a7ad8c9b35ee8999b592aec87920959978850","run":47574866097}}''')
    for v in plan['roots']:
        c=v['component']
        if str(c) in retained:
            item=retained[str(c)]; expected_head=item['head']; expected_run=item['run']
        else:
            item=byname['W117-1443-original-leaf-'+str(c)]; expected_head=os.environ['GITHUB_SHA']; expected_run=int(os.environ['GITHUB_RUN_ID'])
        url='repos/tharunekam/math-work/actions/artifacts/'+str(item['id'])
        m=json.loads(subprocess.check_output(['gh','api',url]));assert m['workflow_run']['head_sha']==expected_head and m['workflow_run']['id']==expected_run
        b=subprocess.check_output(['gh','api',url+'/zip']);assert 'sha256:'+sha(b)==item['digest']==m['digest'] and len(b)==m['size_in_bytes']
        with zipfile.ZipFile(io.BytesIO(b))as z:
            doc=json.loads(z.read('verified.json'));assert doc['head']==expected_head and doc['component']==c and doc['raw_sha256']==v['raw_sha256'] and doc['guard']==v['source_guard']
            bundle=z.read('source-objects.tgz');assert sha(bundle)==doc['archive_sha256']
            with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz')as tt:
                hs=doc['source_object_sha256'];assert set(x.name for x in tt if x.isfile())==set(hs)
                for n,digest in hs.items():
                    assert Path(n).name==n and n.endswith(('.lean','.olean'))
                    b=tt.extractfile(n).read();assert sha(b)==digest
                    if n in observed:assert observed[n]==digest
                    else:observed[n]=digest;(formal/n).write_bytes(b)
        assets.append(dict(component=c,id=item['id'],sha256=m['digest'],file_count=len(hs)))
    (out/'physical-inputs.json').write_text(json.dumps(assets,indent=2)+'\n')
    shutil.copyfile(packet/'Original1443.lean',formal/'Original1443.lean');mods=['Original1443']
    expected=['Green17Bridge.Cover1443.original1443']
else:raise ValueError(mode)
version=subprocess.check_output(['lean','--version'],cwd=formal,text=True).strip();assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
fc=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal,text=True).strip();ml=subprocess.check_output(['git','rev-parse','HEAD'],cwd=formal/'.lake/packages/mathlib',text=True).strip()
assert fc=='9097e2f90e66d2f6244209cb1c07f7120d17ec53' and ml=='0df444a360eaa60ab8c11dca51a86af692955474'
env=dict(os.environ,LEAN_PATH=str(formal)+':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=formal,text=True).strip());objects={};decls={}

from concurrent.futures import ThreadPoolExecutor
def check(n):
    cmd=['lean','-Dexponentiation.threshold=512','-j1','-s','65536','-o',n+'.olean',n+'.lean'];timer=out/(n+'.time')
    print('Checking',n,flush=True)
    p=subprocess.run(['/usr/bin/time','-f','%e %M %x','-o',str(timer),*cmd],cwd=formal,env=env,capture_output=True,text=True)
    log=p.stdout+p.stderr;(out/(n+'.log')).write_text(log)
    if p.returncode or re.search(r'warning:|error:|sorryAx|ofReduceBool',log):raise RuntimeError((n,p.returncode,log[-3000:]))
    found={}
    for line in log.splitlines():
        if " depends on axioms: [" in line:
            t,_,ax=line.partition(" depends on axioms: [");assert ax.endswith(']');ax=ax[:-1]
            assert set(ax.split(', '))<={'propext','Classical.choice','Quot.sound'}
            found[t.strip().strip("'")]=ax
        elif line.endswith(' does not depend on any axioms'):found[line.removesuffix(' does not depend on any axioms').strip().strip("'")]=''
    return dict(module=n,command=cmd,exit=p.returncode,time=timer.read_text().strip(),stdout=log),found
import itertools
for key,block in itertools.groupby(mods,key=lambda n:'independent-cuts' if re.fullmatch(r'CanonicalCase1443Choice\d+Cuts\d+',n) else 'independent-states' if re.fullmatch(r'CanonicalCase1443Choice\d+States\d+',n) else n):
    names=list(block)
    with ThreadPoolExecutor(max_workers=min(2,len(names))) as pool:
        for n,(record,found) in zip(names,pool.map(check,names)):
            with (out/'steps.jsonl').open('a')as file:file.write(json.dumps(record)+'\n')
            decls.update(found)
            for ext in ['lean','olean']:
                f=formal/(n+'.'+ext);objects[f.name]=sha(f.read_bytes())
assert all(t in decls for t in expected),(expected,decls)
archive=out/'source-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4)as t:
    for n in objects:t.add(formal/n,arcname=n)
doc=dict(head=os.environ['GITHUB_SHA'],mode=mode,formal=fc,mathlib=ml,lean=version,original=plan['formula_sha256'],roster=plan['roster_sha256'],modules=len(mods),source_object_sha256=objects,archive_sha256=sha(archive.read_bytes()),decls={n:decls[n] for n in expected},whole_H4_proved=False)
if mode=='leaf':doc.update(component=component,guard=v['source_guard'],raw_sha256=v['raw_sha256'],words=v['nodes'])
else:doc.update(canonical_id=1443,words=plan['source_ordinals'],immutable_components=assets)
(out/'verified.json').write_text(json.dumps(doc,indent=2)+'\n')
print('Genuine original kernel claim',mode,expected,flush=True)

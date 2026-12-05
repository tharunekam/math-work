"""Compile and physically join 114 source-bound branches of the two original W117 subtrees."""
from pathlib import Path
import base64
import gzip
import hashlib
import io
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import zipfile

root=Path(sys.argv[1]).resolve()
mode=sys.argv[2];formal=Path('formal').resolve();out=Path('receipts').resolve();out.mkdir(exist_ok=True)
packet=Path(__file__).resolve().parent
source=root/'full-kernel-partition/strongest/hitting/direct-1200-1800'
hist=root/'full-kernel-partition/strongest/historical-six'
original=Path('evidence/research/math-fleet/workers/w117/runs/20261205-green17-h4/residual').resolve()
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+bytes(1)+b).hexdigest()
plan=json.loads((packet/'plan.json').read_bytes())
formula=original/'inputs/formula.cnf';roster=source.parent/'regional-first-four/canonical-roster.json'
assert sha(formula.read_bytes())==plan['source_formula_sha256'] and sha(roster.read_bytes())==plan['roster_sha256']
for name,digest in plan['compiled_sources'].items():
    data=(packet/name).read_bytes();assert sha(data)==digest;(formal/name).write_bytes(data)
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

framework=['KernelBridge','ResidualCases','SparseCore','PureCut','OriginalBridge','SignedOfCut','CaseTree','HistoricalCover']
mods=[];expected=[];bound=[];in_assets=[]
def module_file(mod):return formal/(mod+'.lean')
if mode=='cover':
    mods=['KernelBridge','ResidualCases','SparseCore','CaseTree','Third31Cover','Third32Cover']
    expected=['Green17Bridge.Parity1242Third'+s+'.join' for s in ['31','32']]
elif mode=='leaf':
    lane=int(sys.argv[3]);group=plan['groups'][lane];mods=framework[:]
    raws={};records={}
    for suffix,dirname in [('31','third-1-17-31'),('32','third-1-18-32')]:
        src=packet.parent/dirname;sm=(src/'complete.json').read_bytes()
        assert sha(sm)==plan['summary_sha256'][suffix]
        md=json.loads(sm)
        source_witness=b''
        for chunk in md['chunks']:
            piece=base64.b64decode((src/chunk['name']).read_text().strip(),validate=True)
            assert len(piece)==chunk['length'] and sha(piece)==chunk['sha256'] and chunk['offset']==len(source_witness)
            source_witness+=piece
        assert sha(source_witness)==md['joined_raw_sha256'] and len(source_witness)==2*md['original_words']
        records[suffix]=md;raws[suffix]=source_witness
    for assigned in group['items']:
        suffix=assigned['suffix'];md=records[suffix];node=md['nodes'][assigned['node']-1]
        assert node['type']=='source-original-ap'
        case=md['cases'][node['tape']];offset=case['offset_bytes'];words=case['words']
        raw=raws[suffix][offset:offset+2*words];assert sha(raw)==assigned['sha256']==case['raw_sha256']
        assert words==assigned['words'] and node['prefix']==case['prefix']
        gz=gzip.compress(raw,compresslevel=6,mtime=0)
        input_record=dict(canonical_id=1242,component=assigned['component'],source_checked=True,
            source_roster_git='858730a9e0d947ca88c10b054d97980925d7640e',guard=case['signed_original_cube'],
            compressed_sha256=sha(gz),original_ordinal_sha256=sha(raw),original_proof=dict(nodes=words))
        with tempfile.TemporaryDirectory() as temp:
            where=Path(temp);(where/'input.json').write_text(json.dumps(input_record));(where/'tape.gz').write_bytes(gz)
            subprocess.run([sys.executable,str(source/'kernel_case.py'),str(where/'input.json'),str(where/'tape.gz'),str(formal)],check=True)
        name=assigned['name'];manifest=(formal/(name+'-sources.json')).read_bytes();m=json.loads(manifest)
        assert m['true_AP_words']==words
        for mod in m['modules']:assert sha(module_file(mod).read_bytes())==m['source_sha256'][mod]
        mods+=m['modules'];expected.append('GreenHitting.'+name+'.signedOriginal')
        bound.append(dict(name=name,source_guard=case['signed_original_cube'],ordinal_sha256=sha(raw),words=words,
            generated_modules=len(m['modules']),source_manifest_sha256=sha(manifest)))
        (out/(name+'-sources.json')).write_bytes(manifest)
    assert sum(x['words'] for x in bound)==group['sum']
elif mode=='join':
    items=json.loads(subprocess.check_output(['gh','api',f"repos/tharunekam/math-work/actions/runs/{os.environ['GITHUB_RUN_ID']}/artifacts?per_page=100"]))['artifacts']
    byname={a['name']:a for a in items};canonical={};wanted=set()
    for lane in range(8):
        group=plan['groups'][lane];asset=byname['W117-rank-independent-kernel-part-'+str(lane)]
        api='repos/tharunekam/math-work/actions/artifacts/'+str(asset['id'])
        meta=json.loads(subprocess.check_output(['gh','api',api]))
        assert meta['workflow_run']['id']==int(os.environ['GITHUB_RUN_ID']) and meta['workflow_run']['head_sha']==os.environ['GITHUB_SHA']
        zipped=subprocess.check_output(['gh','api',api+'/zip'])
        assert len(zipped)==meta['size_in_bytes'] and 'sha256:'+sha(zipped)==meta['digest']==asset['digest']
        with zipfile.ZipFile(io.BytesIO(zipped)) as zip:
            doc=json.loads(zip.read('verified.json'));assert doc['head']==os.environ['GITHUB_SHA'] and doc['mode']=='leaf' and doc['lane']==lane
            assert {x['name']:x['ordinal_sha256'] for x in doc['leaves']}=={x['name']:x['sha256'] for x in group['items']}
            wanted.update(x['name'] for x in doc['leaves'])
            bundle=zip.read('source-objects.tgz');assert sha(bundle)==doc['archive_sha256']
            with tarfile.open(fileobj=io.BytesIO(bundle),mode='r:gz') as tar:
                hashes=doc['source_object_sha256'];assert set(x.name for x in tar if x.isfile())==set(hashes)
                for n,digest in hashes.items():
                    assert Path(n).name==n and n.endswith(('.olean','.lean'))
                    data=tar.extractfile(n).read();assert sha(data)==digest
                    if n in canonical:assert canonical[n]==digest
                    else:canonical[n]=digest;(formal/n).write_bytes(data)
        in_assets.append(dict(lane=lane,id=meta['id'],digest=meta['digest'],bytes=meta['size_in_bytes']))
    assert len(wanted)==114
    mods=['Third31Cover','Third32Cover','Third31Original','Third32Original']
    expected=['Green17Bridge.Parity1242Third'+s+'.original' for s in ['31','32']]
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

for key,subgroup in itertools.groupby(mods,key=lambda n:'cut' if re.fullmatch(r'CanonicalCase1242Choice\d+Cuts\d+',n) else 'state' if re.fullmatch(r'CanonicalCase1242Choice\d+States\d+',n) else n):
    names=list(subgroup)
    with ThreadPoolExecutor(max_workers=min(2,len(names))) as pool:
        for n,(result,found) in zip(names,pool.map(check,names)):
            with (out/'steps.jsonl').open('a') as handle:
                handle.write(json.dumps(result)+'\n')
            decls.update(found)
            for ext in ['lean','olean']:
                x=formal/(n+'.'+ext);objects[x.name]=sha(x.read_bytes())
assert all(n in decls for n in expected),(expected,decls)
archive=out/'source-objects.tgz'
with tarfile.open(archive,'w:gz',compresslevel=4) as tar:
    for name in objects:tar.add(formal/name,arcname=name)
doc=dict(mode=mode,head=os.environ['GITHUB_SHA'],run=os.environ['GITHUB_RUN_ID'],formal=fc,mathlib=ml,lean=version,
    formula=plan['source_formula_sha256'],roster=plan['roster_sha256'],source_object_sha256=objects,
    archive_sha256=sha(archive.read_bytes()),decls={n:decls[n] for n in expected},whole_H4_proved=False)
if mode=='leaf':doc.update(lane=lane,leaves=bound)
elif mode=='join':doc.update(original_subtrees=[[1,17,31],[1,18,32]],original_words=plan['original_visits'],authenticated_inputs=in_assets)
(out/'verified.json').write_text(json.dumps(doc,indent=2)+'\n')
print('ORDINARY ORIGINAL W117',mode,expected,flush=True)

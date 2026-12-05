"""Check the complete Lean source of each signed guard and preserve each successful original-CNF proof."""
from pathlib import Path
from hashlib import sha256
import argparse,json,os,re,shutil,subprocess,sys,tarfile,zipfile,io
from github_checkpoint import publish
H=lambda b:sha256(b).hexdigest()
p=argparse.ArgumentParser();p.add_argument('mode',choices=['pilot','batch']);p.add_argument('shard',type=int);p.add_argument('source',type=Path);p.add_argument('old',type=Path);p.add_argument('work',type=Path);p.add_argument('--archive-engine',type=Path)
a=p.parse_args();src=a.source.resolve();work=a.work.resolve();work.mkdir(parents=True,exist_ok=True);engine=work/'engine';engine.mkdir(exist_ok=True)
ex=src/'spectrum/reductions/lean/exact87'
cases=ex/'case-manifest.json'
assert H(cases.read_bytes())=='18e59d101d6523cc5b81fb3e66936d078046b17896d3ff5ae172fcf5fdc91db2'
case_rows={t['id']:t for t in json.loads(cases.read_bytes())}
summary=json.loads((ex/'sources.json').read_bytes());assert len(case_rows)==87 and summary['case_manifest_sha256']==H(cases.read_bytes())
bundle=work/'case-bundles';bundle.mkdir(exist_ok=True)
casepath=work/'source-cases';casepath.mkdir(exist_ok=True)
def check(mods,path,env):
    return subprocess.run([sys.executable,str(src/'compile_module.py'),*mods],cwd=path,env=env).returncode
def env_for(path):return dict(os.environ,LEAN_PATH=str(path)+os.pathsep+str(engine)+os.pathsep+os.environ.get('LEAN_PATH',''))
if a.mode=='pilot':
    old=a.old.resolve()
    with zipfile.ZipFile(old/'eight.zip') as z:
        assert H((old/'eight.zip').read_bytes())=='c1af887febfca8d32cc60ca603e06960e08c4feb303a0950d6fef28f45faa755'
        for n in ['KernelBridge.olean','OriginalBridge.olean']:(engine/n).write_bytes(z.read('formal/'+n))
        with tarfile.open(fileobj=io.BytesIO(z.read('evidence/link-evidence/linked-cut-objects.tar.xz')),mode='r:xz') as t:(engine/'PureCut.olean').write_bytes(t.extractfile('PureCut.olean').read())
    with zipfile.ZipFile(old/'signed.zip') as z:
        assert H((old/'signed.zip').read_bytes())=='782a1589756b39f84fa651c63e19d1b29a3ac86974e59ffec22c59eae4ceab1d'
        (engine/'SignedOfCut.olean').write_bytes(z.read('SignedOfCut.olean'))
    for n in ['SignedReplay','SignedOriginal']:
        shutil.copy(src/'spectrum/reductions/lean'/(n+'.lean'),engine/(n+'.lean'))
    assert check(['SignedReplay','SignedOriginal'],engine,env_for(engine))==0
    with zipfile.ZipFile(work/'checked-engine.zip','w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for x in sorted(engine.iterdir()):z.write(x,x.name)
    selected=[153];shards=[s for s in summary['shards'] if 153 in s['ids']]
else:
    assert a.archive_engine and a.archive_engine.is_file()
    with zipfile.ZipFile(a.archive_engine) as base: base.extractall(engine)
    for m in ['SignedReplay','SignedOriginal']:
        j=json.loads((engine/(m+'.json')).read_bytes());assert j['exit']==0 and H((engine/(m+'.olean')).read_bytes())==j['object_sha256'] and H((engine/(m+'.lean')).read_bytes())==j['source_sha256']
    shards=[summary['shards'][a.shard]]
    selected=sorted((i for i in shards[0]['ids'] if i!=153),key=lambda i:case_rows[i]['independently_checked_nodes'])
for sh in shards:
    f=ex/sh['file'];assert H(f.read_bytes())==sh['sha256']
    with zipfile.ZipFile(f) as z:
        for i in selected:
            c=case_rows[i];r=casepath/str(i);r.mkdir(exist_ok=True)
            for m in c['modules']:
                raw=z.read(str(i)+'/'+m+'.lean');assert H(raw)==c['source_files'][m];(r/(m+'.lean')).write_bytes(raw)
failures=[];done=[];dest='research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/lean/exact87/checked'
for i in selected:
    c=case_rows[i];r=casepath/str(i)
    status=check(c['modules'],r,env_for(r))
    if status:
        failures.append(i)
        print('Stopped this guard at its first failed module',i,flush=True)
        continue
    receipts={}
    for m in c['modules']:
        j=json.loads((r/(m+'.json')).read_bytes());assert str(j['run_id'])==os.environ['GITHUB_RUN_ID'] and j['exit']==0
        assert H((r/(m+'.lean')).read_bytes())==j['source_sha256']==c['source_files'][m] and H((r/(m+'.olean')).read_bytes())==j['object_sha256']
        assert (r/(m+'.log')).read_text()==j['stdout']
        receipts[m]=j
    final=c['modules'][-1];log=receipts[final]['stdout'];assert "'W117ExactGuard"+str(i)+".original' depends on axioms:" in log
    axs=set(re.findall(r"' depends on axioms: \[([^\]]*)\]",log));assert axs and all(set(s.split(', '))<={'propext','Classical.choice','Quot.sound'} for s in axs)
    archive=bundle/(str(i)+'.zip')
    with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for m in c['modules']:
            for ext in ['lean','olean','json','log']:z.write(r/(m+'.'+ext),m+'.'+ext)
    cert=dict(id=i,run=os.environ["GITHUB_RUN_ID"],source=os.environ["GITHUB_SHA"],native_source_sha256=c['source_sha256'],ordinary_lean_modules=len(receipts),cuts=c['cuts'],visits=c['independently_checked_nodes'],kernel_theorem='W117ExactGuard'+str(i)+'.original',stdout=log,final_object_sha256=receipts[final]['object_sha256'],capsule_sha256=H(archive.read_bytes()))
    body=(json.dumps(cert,indent=2)+'\n').encode();(bundle/(str(i)+'.json')).write_bytes(body)
    commit=publish(dest,str(i),{'kernel.zip':archive.read_bytes(),'index.json':body},'W117: authenticate original canonical signed guard '+str(i)+' with '+str(c['cuts'])+' genuine ordinary Lean cuts')
    done.append([i,commit]);print('Published original guard',i,commit,flush=True)
(work/'job-summary.json').write_text(json.dumps(dict(mode=a.mode,shard=a.shard,selected=selected,committed=done,failed=failures),indent=2)+'\n')
if failures:raise SystemExit(1)

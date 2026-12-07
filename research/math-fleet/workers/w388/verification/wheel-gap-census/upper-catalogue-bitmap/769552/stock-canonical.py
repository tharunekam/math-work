"""Freshly build the actual full-catalogue lower bound with the worker's authenticated source archive."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys,tarfile,time

root=Path(sys.argv[1]).resolve()
other=Path(sys.argv[2]).resolve()
out=Path(sys.argv[3]).resolve();out.mkdir(parents=True,exist_ok=False)
zipfile=root/'769551-source-and-receipts.tar.gz'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(zipfile)=='e934d996adec3fdadcbed52573b005c42e344a049f3a57d5d59ed6168086e02b'
with tarfile.open(zipfile)as ar:
    expected=ar.extractfile('SHA256SUMS').read().decode().splitlines()
    for line in expected:
        digest,name=line.split('  ',1);inside=Path(name)
        assert not inside.is_absolute() and '..' not in inside.parts
        data=ar.extractfile(name).read()
        assert hashlib.sha256(data).hexdigest()==digest
        p=out/inside;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(data)
for n in ['PrimeProgressions','PrimeCover769552','CanonicalPrimeCover769552']:
    shutil.copy(root/(n+'.lean'),out/(n+'.lean'))
for n in ['ExtremalRepacking','TightPhases','ExtractTight','ResidueDomination','AveragedRepair','SplitRequests','CanonicalExtremal']:
    shutil.copy(other/(n+'.lean'),out/(n+'.lean'))
lean=shutil.which('lean');version=subprocess.check_output([lean,'--version'],text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
paths=[out,out/'support',out/'slices']
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,paths))+os.pathsep+os.environ['LEAN_PATH'])
rows=[]
def compile(f,count):
    dest=f.with_suffix('.olean')
    args=[lean,'-j1','-M2800','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(f.parent),'-o',str(dest),str(f)]
    start=time.monotonic();proc=subprocess.run(args,cwd=f.parent,env=env,capture_output=True)
    raw=proc.stdout+proc.stderr;messages=[json.loads(s)for s in raw.splitlines()if s]
    audits=[m['data']for m in messages if 'axioms' in m.get('data','')]
    ax=set(a for v in audits for g in re.findall(r'\[([^\]]*)\]',v)for a in g.split(', '))
    ok=proc.returncode==0 and len(audits)==count and dest.is_file() and all(m['severity']=='information'for m in messages) and ax<={'propext','Classical.choice','Quot.sound'}
    rows.append(dict(module=f.stem,source_sha256=sha(f),command=args,elapsed=round(time.monotonic()-start,3),exit=proc.returncode,output_sha256=sha(dest)if dest.exists()else None,accepted=ok,raw_stdout=raw.decode()))
    (out/'canonical-receipts.json').write_text(json.dumps(dict(lean=version,modules=rows),indent=2)+'\n')
    print(f.stem,proc.returncode,len(audits),ok,flush=True)
    if not ok:raise SystemExit(1)
for n in ['CoverBlock','BitCover']:
    f=out/'support'/(n+'.lean')
    compile(f,len(re.findall(r'(?m)^#print axioms ',f.read_text())))
manifest=json.loads((out/'slices/slices.json').read_bytes())
for n in manifest['order']:
    f=out/'slices'/(n+'.lean')
    assert sha(f)==manifest['sources'][f.name]
    compile(f,0 if n in ('Bit769552Anchor','Bit769552LightAnchor') else 1)
for n,count in [('PrimeProgressions',1),('PrimeCover769552',1),('CanonicalPrimeCover769552',1),
                ('ExtremalRepacking',5),('TightPhases',3),('ExtractTight',1),('ResidueDomination',2),
                ('AveragedRepair',1),('SplitRequests',4),('CanonicalExtremal',4)]:
    compile(out/(n+'.lean'),count)

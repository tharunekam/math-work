from pathlib import Path
import gzip,hashlib,json,tarfile,subprocess
s=Path('/tmp/6070-lean/fork-recheck')
fc=Path('/workspace/scratch/619c7e5ce9e8/formal')
upper=s/'fcupper'
objects=upper/'.lake/build/lib/lean'
modules=sorted(str(p.relative_to(objects).with_suffix('')) for p in objects.rglob('*.olean') if 'OMAReductions' not in p.parts)
assert len(modules)==16
sources={}
for m in modules:
    p=m+'.lean'
    h=subprocess.check_output(['git','-C',str(fc),'rev-parse','HEAD:'+p],text=True).strip()
    actual=subprocess.check_output(['git','-C',str(fc),'hash-object',p],text=True).strip()
    assert h==actual and len(h)==40
    sources[p]=h
project=sorted(p for p in (upper/'.lake/build').rglob('*') if p.is_file() and 'OMAReductions' not in p.parts and not p.name.endswith('.setup.json'))
manifest={'scope':'16 exact original FormalConjectures modules rebuilt during clean Linux official prerequisite build; each normal .trace has synthetic=false; all generated outputs and .hash files other than host-specific .setup.json are included. The other pinned third-party/source-identical prerequisites still need their original upstream cache.','environment':json.loads((s/'results/environment.json').read_text()),'pinnedSources':sources,'sha256':{p.relative_to(upper).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in project}}
for m in modules:
 trace=json.loads((objects/(m+'.trace')).read_text()); assert trace['synthetic']==False
manifestpath=s/'stock-fc-cache-manifest.json';manifestpath.write_text(json.dumps(manifest,indent=2)+'\n')
out=s/'stock-fc-originals.tar.gz'
with out.open('wb') as f,gzip.GzipFile(fileobj=f,mode='wb',mtime=0) as gz,tarfile.open(fileobj=gz,mode='w') as tar:
 for p in project+[manifestpath]:
    info=tar.gettarinfo(str(p),arcname=p.relative_to(upper).as_posix() if p!=manifestpath else p.name)
    info.uid=info.gid=0; info.uname=info.gname=''; info.mtime=0
    with p.open('rb') as src: tar.addfile(info,src)
print(len(modules),len(project),out.stat().st_size,hashlib.sha256(out.read_bytes()).hexdigest())

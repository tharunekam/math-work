"""Generate each positive-hint proof from its exact source rows and compile every physical module."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tarfile, time
code,work,results=map(lambda a:Path(a).resolve(),sys.argv[1:4])
work.mkdir(parents=True,exist_ok=True);results.mkdir(parents=True,exist_ok=True)
shutil.copy2(code/'Boundary54Rules.lean',work/'Boundary54Rules.lean')
record=[]
def build(name,expected=None):
    s=work/(name+'.lean');o=work/(name+'.olean');source=hashlib.sha256(s.read_bytes()).hexdigest()
    if expected:assert expected==source,(name,expected,source)
    cmd=['lean','-j1','-DElab.async=false','-o',o.name,s.name]
    started=time.monotonic()
    r=subprocess.run(['/usr/bin/time','-f','peak_kib=%M',*cmd],cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env={**os.environ,'LEAN_PATH':str(work)})
    (results/(name+'.log')).write_text(r.stdout)
    messages=[s for s in r.stdout.splitlines() if re.search(r'(?:^|\s)(?:error:|warning:|sorryAx|Lean.ofReduceBool)',s)]
    assert r.returncode==0 and not messages,(name,r.returncode,r.stdout[-4500:])
    record.append({'name':name,'command':cmd,'exit':r.returncode,'source':source,'object':hashlib.sha256(o.read_bytes()).hexdigest(),'elapsed':round(time.monotonic()-started,3),'axioms':[l for l in r.stdout.splitlines() if 'depends on axioms:' in l]})
    (results/'module-receipts.json').write_text(json.dumps(record,indent=2)+'\n');print(name,record[-1]['elapsed'],flush=True)
build('Boundary54Rules')
subprocess.run([sys.executable,'-I',str(code/'translate-boundary54.py'),str(code),str(work)],check=True)
manifest=json.loads((work/'boundary54-sources.json').read_text())
assert (manifest['steps'],manifest['hints'])==(3028,136603)
for item in manifest['modules']:build(item['name'],item['sha256'])
archive=results/'boundary54-objects.tar.xz'
with tarfile.open(archive,'w:xz',preset=2) as tar:
    for f in sorted([*work.glob('*.lean'),*work.glob('*.olean'),*work.glob('*-sources.json')]):tar.add(f,arcname=f.name)
print('ARCHIVE',archive.stat().st_size,hashlib.sha256(archive.read_bytes()).hexdigest(),flush=True)

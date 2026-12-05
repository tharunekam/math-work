"""Generate each positive-hint proof from its exact source rows and compile every physical module."""
from pathlib import Path
import hashlib, json, os, re, shutil, subprocess, sys, tarfile, time
code,work,results=map(lambda a:Path(a).resolve(),sys.argv[1:4]);large=int(sys.argv[4]);assert large in (15,16)
work.mkdir(parents=True,exist_ok=True);results.mkdir(parents=True,exist_ok=True)
shutil.copy2(code/'Adjacent69Rules.lean',work/'Adjacent69Rules.lean')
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
build('Adjacent69Rules')
minimum={13:70,14:71,15:219,16:221};steps={13:(1,20),14:(1,20),15:(1318,80209),16:(1386,75784)}
for target in ([13,15] if large==15 else [14,16]):
    n=minimum[target]
    shutil.copy2(code/f'minimal69-{n}-{target}.trim.lrat',work)
    subprocess.run([sys.executable,'-I',str(code/'translate.py'),str(n),str(target),'24',str(work),str(work)],check=True)
    manifest=json.loads((work/f'adjacent69-{target}-sources.json').read_text())
    assert (manifest['steps'],manifest['hints'])==steps[target]
    for m in manifest['modules']:build(m['name'],m['sha256'])
archive=results/f'adjacent69-{large}-objects.tar.xz'
with tarfile.open(archive,'w:xz',preset=2) as tar:
    for f in sorted([*work.glob('*.lean'),*work.glob('*.olean'),*work.glob('*-sources.json')]):tar.add(f,arcname=f.name)
print('ARCHIVE',archive.stat().st_size,hashlib.sha256(archive.read_bytes()).hexdigest(),flush=True)

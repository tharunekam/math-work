"""Restore genuine geometric modules, check compatible inherited witnesses, and link the exact finite residual."""
from pathlib import Path
import argparse,hashlib,json,os,shutil,subprocess,sys,zipfile
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('mode',choices=['part','outer','link']);p.add_argument('packet',type=Path);p.add_argument('work',type=Path)
p.add_argument('--part',type=int);p.add_argument('--inherited',type=Path)
a=p.parse_args();packet=a.packet.resolve();w=a.work.resolve();w.mkdir(exist_ok=True,parents=True);here=Path(__file__).resolve().parent
lean=shutil.which('lean');assert lean and '819816b2' in subprocess.check_output([lean,'--version'],text=True)
REPO='repos/tharunekam/math-work';RUN=47461979201
api=lambda url:json.loads(subprocess.check_output(['gh','api',url]))
h=lambda b:hashlib.sha256(b).hexdigest()
def audit(mod):
    return subprocess.run([sys.executable,str(here/'check_module.py'),str(w),lean,mod],check=True)
def fetch(m,target):
    with target.open('wb') as f:subprocess.run(['gh','api',f'{REPO}/actions/artifacts/{m["id"]}/zip'],stdout=f,check=True)
    assert 'sha256:'+h(target.read_bytes())==m['digest'] and target.stat().st_size==m['size_in_bytes']
run=api(f'{REPO}/actions/runs/{RUN}')
assert run['conclusion']=='success' and run['head_sha']=='2c4e01c118d63aaf4c8c1833925e6b5b485f421e' and run['head_branch']=='research/math-fleet/w40'
ms=api(f'{REPO}/actions/runs/{RUN}/artifacts?per_page=100')['artifacts'];assert len(ms)==33
subprocess.run([sys.executable,str(here/'assemble.py'),str(packet),str(w)],check=True)
report=w/'report';report.mkdir(exist_ok=True)
if a.mode=='link':
    assert a.inherited is not None
    zips=w/'downloads';zips.mkdir(exist_ok=True)
    (zips/'metadata.json').write_text(json.dumps(ms)+'\n')
    for m in ms:fetch(m,zips/('index.zip' if m['name'].endswith('-index') else str(m['id'])+'.zip'))
    subprocess.run([sys.executable,str(here/'authenticate.py'),str(packet),str(zips),str(w),str(report)],check=True)
    assignments=json.loads((w/'part-assignments.json').read_bytes())['partitions']
    for name in ['ProbeOuter']+[f'InheritedProbe{j}' for j in range(64)]:
        files=list(a.inherited.rglob(name+'.json'));assert len(files)==1,name
        rec=json.loads(files[0].read_bytes());obj=files[0].with_suffix('.olean')
        assert rec['exit']==0 and rec['source_sha256']==h((w/(name+'.lean')).read_bytes()) and rec['olean_sha256']==h(obj.read_bytes())
        assert not rec['stderr'] and 'sorryAx' not in rec['stdout'] and 'warning:' not in rec['stdout']
        if name.startswith('InheritedProbe'):
            ix=int(name.removeprefix('InheritedProbe'))
            for i in assignments[ix]:assert f"'{name}.step{i}' depends on axioms: [propext, Classical.choice, Quot.sound]" in rec['stdout']
        shutil.copyfile(obj,w/obj.name);shutil.copyfile(files[0],report/(name+'.json'))
    for mod in ['ProbeScope','Probe503','Probe1047','ProbeRemaining349','ProbeCanonical']:
        audit(mod);shutil.copyfile(w/(mod+'.json'),report/(mod+'.json'));shutil.copyfile(w/(mod+'.lean'),report/(mod+'.lean'))
    shutil.copyfile(w/'part-assignments.json',report/'part-assignments.json')
else:
    meta=next(m for m in ms if m['name']=='w40-probe-geometric-0');zf=w/'seed.zip';fetch(meta,zf)
    with zipfile.ZipFile(zf) as z:
        b=z.read('ProbeBase.olean');assert h(b)=='202e6466c930ecc7545d2d477062e690874e63356f2d0a11a990bb8651aed4e3';(w/'ProbeBase.olean').write_bytes(b)
    audit('ProbeScope')
    mods=['ProbeOuter'] if a.mode=='outer' else [f'InheritedProbe{j}' for j in range(a.part,64,16)]
    for mod in mods:
        audit(mod)
        for ext in ['.json','.olean']:shutil.copyfile(w/(mod+ext),report/(mod+ext))

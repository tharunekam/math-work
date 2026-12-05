"""Run one pinned proof, preserving a source-bound transcript and object before moving on."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import subprocess
import time

ROOT=Path(__file__).resolve().parents[2]
LEAN='/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1/bin/lean'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check(source,build,archive,extra,registered):
    src=source.resolve();build.mkdir(parents=True,exist_ok=True);archive.mkdir(parents=True,exist_ok=True)
    env=dict(os.environ)
    root=ROOT/'verifier/fc'
    paths=[build,*extra,root/'.lake/build/lib/lean',*((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env['LEAN_PATH']=':'.join(str(p.resolve()) for p in paths)
    original=src.read_bytes()
    deps={}
    for module in re.findall(r'^import (\S+)$',original.decode(),re.M):
        if module.startswith(('Mathlib','Init')):continue
        p=next((r/(module.replace('.','/')+'.olean') for r in paths
                if (r/(module.replace('.','/')+'.olean')).exists()),None)
        if p:deps[module]=sha(p.read_bytes())
    version=subprocess.check_output([LEAN,'--version'],text=True).strip()
    assert 'version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
    name=src.stem;obj=build/(name+'.olean');log=archive/(name+'.log')
    cmd=[LEAN,'-j1','-DautoImplicit=false','-o',str(obj),src.name]
    if registered:
        cmd=['python3',str(registered),*cmd]
    start=time.monotonic()
    with log.open('wb') as f:
        proc=subprocess.run(cmd,cwd=src.parent,env=env,stdout=f,stderr=subprocess.STDOUT)
    original_log=log.read_bytes();s=original_log.decode()
    print(name,proc.returncode,round(time.monotonic()-start,3),s[-1200:],flush=True)
    record={'source':src.name,'compiler':version,'command':cmd,'native_exit':proc.returncode,
            'seconds':round(time.monotonic()-start,3),'source_bytes':len(original),'source_sha256':sha(original),
            'log_sha256':sha(original_log),'dependency_objects':deps}
    if proc.returncode:
        (archive/(name+'-failed.json')).write_text(json.dumps(record,indent=2)+'\n')
        return False
    assert 'sorryAx' not in s and 'error:' not in s and original==src.read_bytes()
    axioms={}
    for theorem in re.findall(r'^#print axioms ([\w.]+)\s*$',original.decode(),re.M):
        m=re.search(re.escape(theorem)+r"'? depends on axioms:\s*\[([^\]]*)\]",s,re.S)
        if m:
            used=sorted(n.strip() for n in m[1].split(',') if n.strip())
        else:
            assert re.search(re.escape(theorem)+r"'? does not depend on any axioms",s),theorem
            used=[]
        assert set(used)<={'propext','Quot.sound','Classical.choice'}
        axioms[theorem]=used
    data=obj.read_bytes()
    record.update(object_bytes=len(data),object_sha256=sha(data),axioms=axioms)
    (archive/(name+'.olean.xz')).write_bytes(lzma.compress(data,preset=2))
    (archive/(name+'.json')).write_text(json.dumps(record,indent=2)+'\n')
    return True

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('source',type=Path,nargs='+');ap.add_argument('--extra',type=Path,action='append',default=[])
    ap.add_argument('--build',type=Path,default=Path('/tmp/659b-cycle-bundle'))
    ap.add_argument('--archive',type=Path,default=Path(__file__).resolve().parent/'native-bundle')
    ap.add_argument('--registered',type=Path)
    a=ap.parse_args()
    for s in a.source:
        if not check(s,a.build.resolve(),a.archive.resolve(),a.extra,a.registered):
            raise SystemExit(1)

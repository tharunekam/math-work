"""Rebuild the complete Paley cut certificate directly from authenticated Git blobs."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys

BASE = Path.cwd()
CHECKOUT = BASE / 'patch'
OUT = BASE / 'results'
STAGE = BASE / 'stage'
SRC = 'research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/maximum-trace-refinement/published-increment/'
SPEC = {"RamseyPaleyBase":5,"RamseyPaleyDuality":4,"RamseyPaleyFourCores":5,"RamseyTensorSums":2,"RamseyPaleyTensor":2,"RamseyPaleyTensorPacking":4,"RamseyPaleyIntegerCap":3,"RamseyPaleyRoundedTensor":3,"RamseyPaleyCompression":6,"RamseyPaleySquare":1,"RamseyPaleyHandle":2,"RamseyPaleySquareMaximum":3}
APPROVED = {'propext', 'Classical.choice', 'Quot.sound'}
PIN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'

def git(*args):
    return subprocess.check_output(['git','-C',str(CHECKOUT),*args])

def check():
    OUT.mkdir(exist_ok=True)
    STAGE.mkdir(exist_ok=True)
    objdir = OUT / 'objects'
    objdir.mkdir(exist_ok=True)
    lean = os.environ['NATIVE_LEAN']
    release = subprocess.check_output([lean,'--version'],text=True).strip()
    assert PIN in release
    head = git('rev-parse','HEAD').decode().strip()
    assert head == os.environ.get('SOURCE_SHA', os.environ['GITHUB_SHA'])
    env = dict(os.environ, LEAN_PATH=str(objdir))
    modules = {}
    for name,count in SPEC.items():
        path = SRC + name + '.lean'
        blob = git('show','HEAD:'+path)
        oid = git('rev-parse','HEAD:'+path).decode().strip()
        assert hashlib.sha1(f'blob {len(blob)}\0'.encode()+blob).hexdigest() == oid
        source = STAGE / (name+'.lean')
        source.write_bytes(blob)
        expected = re.findall(r'(?m)^#print axioms ([\w.]+)\s*$',blob.decode())
        assert len(set(expected)) == count
        imports = [x for x in re.findall(r'(?m)^import ([\w.]+)\s*$', blob.decode()) if x in SPEC]
        blocked = [x for x in imports if not modules[x]['accepted']]
        if blocked:
            modules[name] = {'accepted':False,'blocked':blocked}
            continue
        obj = objdir / (name+'.olean')
        cmd = [lean,'-j1','-DElab.async=false','-DwarningAsError=true','--json','--root='+str(STAGE),'-o',str(obj),str(source)]
        run = subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=720)
        (OUT/(name+'.log')).write_bytes(run.stdout)
        audits = {}
        errors = []
        for line in run.stdout.decode(errors='replace').splitlines():
            if not line.startswith('{'): continue
            m = json.loads(line)
            body = m.get('data','').strip()
            if m.get('severity') in {'warning','error'}: errors.append({'position':m.get('pos'),'message':body})
            a = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",body)
            if a: audits[a[1]] = [x.strip() for x in a[2].split(',') if x.strip()]
            a = re.fullmatch(r"'([^']+)' does not depend on any axioms",body)
            if a: audits[a[1]] = []
        okay = (run.returncode==0 and not errors and set(expected)==set(audits)
                and all(set(xs)<=APPROVED for xs in audits.values())
                and obj.is_file() and obj.read_bytes()[:5]==b'olean')
        modules[name] = {'exit':run.returncode,'command':cmd,'source_blob':oid,'accepted':okay,
                         'audits':audits,'diagnostics':errors,'source_sha256':hashlib.sha256(blob).hexdigest(),
                         'stdout_sha256':hashlib.sha256(run.stdout).hexdigest(),
                         'olean_sha256':hashlib.sha256(obj.read_bytes()).hexdigest() if obj.is_file() else None}
        print(name,'exit',run.returncode,'accepted',okay,'audits',len(audits),json.dumps(errors,ensure_ascii=True),flush=True)
    good=all(m['accepted'] for m in modules.values())
    manifest={'source_commit':head,'lean_version':release,'modules':modules,'all_accepted':good}
    (OUT/'receipt.json').write_text(json.dumps(manifest,indent=2)+'\n',encoding='utf-8')
    if not good: raise SystemExit(1)
    assert len(modules)==12 and sum(len(m['audits']) for m in modules.values())==40

if __name__=='__main__': check()

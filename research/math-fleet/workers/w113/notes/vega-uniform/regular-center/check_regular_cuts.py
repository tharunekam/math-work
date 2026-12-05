"""Run the original regular-center cut classification on the pinned standalone Lean kernel."""
from concurrent.futures import ThreadPoolExecutor
import hashlib, json, lzma, os, re, shutil, subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
WORKER=HERE.parents[2]
REGION=WORKER/'notes/c00-sharpness'
ROOT=Path(os.environ['GITHUB_WORKSPACE'])
OUT=ROOT/'regular-cut-verdict'
BUILD=ROOT/'regular-cut-build'
ALLOWED={'propext','Quot.sound','Classical.choice'}

def sha(b):
    return hashlib.sha256(b).hexdigest()

def read(p):
    return json.loads(p.read_bytes())

def record(name,x):
    (OUT/name).write_text(json.dumps(x,indent=2)+'\n')

def main():
    OUT.mkdir()
    BUILD.mkdir()
    req=read(HERE/'regular-cut-request.json')
    registry=HERE/'regular-cut-registry.json'
    assert sha(registry.read_bytes())==req['registry_sha256']
    for file,meta in read(registry)['files'].items():
        raw=(WORKER/file).read_bytes()
        assert sha(raw)==meta['sha256'] and hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==meta['git_blob'],file
    src=(REGION/'C00PrimitiveGuard.lean').read_bytes()
    raw=lzma.decompress((REGION/'C00PrimitiveGuard.olean.xz').read_bytes())
    original=read(REGION/'C00PrimitiveGuard.json')
    assert original['exit_code']==0 and original['source_sha256']==sha(src)==req['original_source_sha256']
    assert original['object_sha256']==sha(raw)==req['original_object_sha256']
    (BUILD/'C00PrimitiveGuard.lean').write_bytes(src)
    (BUILD/'C00PrimitiveGuard.olean').write_bytes(raw)
    version=subprocess.check_output(['lean','--version'],text=True).strip()
    assert req['lean_revision'] in version
    old=subprocess.check_output(['node',HERE/'verify_pentagon_packing.mjs',HERE/'regular-center.json',HERE/'cycle-packing.json'])
    assert old==(HERE/'packing-verdict.json').read_bytes()
    (OUT/'independent-integer-packing.json').write_bytes(old)
    for n in ['RegularCenterKernel','RegularPentagonPacking']:
        shutil.copyfile(HERE/(n+'.lean'),BUILD/(n+'.lean'))
    subprocess.run(['node',HERE/'emit_cut_classification.mjs',BUILD],check=True)
    emitted=read(HERE/'cut-source-hashes.json')
    assert len(emitted)==34
    for n,h in emitted.items():
        assert sha((BUILD/(n+'.lean')).read_bytes())==h,n
    env=dict(os.environ,LEAN_PATH=str(BUILD))
    successes={}
    def check(n):
        src=BUILD/(n+'.lean')
        body=src.read_text()
        assert not re.search(r'\b(?:sorry|admit|axiom)\b',body),n
        argv=['lean','-j1','-DautoImplicit=false','-o',n+'.olean',src.name]
        proc=subprocess.run(argv,cwd=BUILD,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out=proc.stdout
        (OUT/(n+'.log')).write_bytes(out)
        shutil.copyfile(src,OUT/src.name)
        evidence={'module':n,'version':version,'command':argv,'exit':proc.returncode,'source_sha256':sha(src.read_bytes()),'log_sha256':sha(out),'axioms':{}}
        if proc.returncode:
            record(n+'-failed.json',evidence)
            print(n,out.decode()[-5500:],flush=True)
            raise RuntimeError(n+' failed')
        trace=out.decode()
        for name in re.findall(r'^#print axioms ([\w.]+)$',body,re.M):
            match=re.search(re.escape(name)+r"'? depends on axioms:\s*\[([^\]]*)\]",trace,re.S)
            if match:
                axs=sorted(z.strip() for z in match.group(1).split(',') if z.strip())
            else:
                assert re.search(re.escape(name)+r"'? does not depend on any axioms",trace),name
                axs=[]
            assert set(axs)<=ALLOWED,name
            evidence['axioms'][name]=axs
        obj=BUILD/(n+'.olean')
        evidence['object_sha256']=sha(obj.read_bytes())
        shutil.copyfile(obj,OUT/obj.name)
        record(n+'.json',evidence)
        print(n,'accepted',flush=True)
        return n,evidence
    for n in ['RegularCenterKernel','RegularPentagonPacking','RegularCutCore']:
        k,v=check(n);successes[k]=v
    with ThreadPoolExecutor(max_workers=2) as pool:
        for k,v in pool.map(check,sorted(n for n in emitted if n.startswith('RegularCutPart'))):
            successes[k]=v
    k,v=check('RegularCutComplete');successes[k]=v
    assert req['target'] in v['axioms'] and len(successes)==36
    record('complete.json',{'exit':0,'source_commit':os.environ['GITHUB_SHA'],'target':req['target'],
        'original_source_sha256':sha(src),'original_object_sha256':sha(raw),'version':version,'masks':8192,
        'maximum_cut':168,'ordinary_cuts_at_most':166,'exceptional_masks':8,'restoring_moves':48,
        'source_registry_sha256':req['registry_sha256'],'modules':successes})
if __name__=='__main__':
    main()

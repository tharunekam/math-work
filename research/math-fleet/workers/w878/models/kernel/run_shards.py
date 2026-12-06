"""Build the support modules and check every generated positive table on one pinned toolchain."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import gzip
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def main():
    root,reg,receipts=map(lambda s:Path(s).resolve(),sys.argv[1:])
    receipts.mkdir(exist_ok=True,parents=True)
    base_env=os.environ.copy()
    lean=subprocess.check_output(['lean','--version'],text=True).strip()
    if not lean.startswith('Lean (version 4.33.1,'):raise RuntimeError(lean)
    expected_formal='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
    expected_mathlib='0df444a360eaa60ab8c11dca51a86af692955474'
    formal=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    mathlib=subprocess.check_output(['git','-C','.lake/packages/mathlib','rev-parse','HEAD'],text=True).strip()
    if (formal,mathlib)!=(expected_formal,expected_mathlib):
        raise RuntimeError(f'Unexpected FormalConjectures / Mathlib commits: {formal} {mathlib}')
    (receipts/'environment.json').write_text(json.dumps({'lean':lean,'formal':formal,'mathlib':mathlib,
                                  'worker':os.environ.get('GITHUB_SHA'),'run':os.environ.get('GITHUB_RUN_ID')},indent=2)+'\n')
    inv=json.loads((root/'kernel/positive-inventory.json').read_text())
    archive=root/'kernel/positive-witnesses.json.gz'
    if sha(archive)!=inv['gzip_sha256'] or hashlib.sha256(gzip.decompress(archive.read_bytes())).hexdigest()!=inv['payload_sha256']:
        raise RuntimeError("The positive archive no longer matches its inventory")
    with tempfile.TemporaryDirectory() as temp:
        work=Path(temp).resolve()
        env=base_env.copy()
        env['LEAN_PATH']=os.pathsep.join([str(work),*(str(Path(d).resolve()) for d in env.get('LEAN_PATH','').split(os.pathsep) if d)])
        subprocess.run([sys.executable,str(root/'kernel/build_shards.py'),str(reg),str(archive),str(work)],check=True)
        manifest=json.loads((work/'shards.json').read_text())
        if len(manifest)!=48 or sum(r['rows'] for r in manifest)!=1532:raise RuntimeError("Incomplete shard set")
        shutil.copy(work/'shards.json',receipts/'shards.json')
        for source in [root/'PositiveCases.lean',root/'kernel/PositivePacked.lean']:
            shutil.copy(source,work/source.name)
        def compile_module(name,expected_axiom,expected_sha=None):
            source=work/(name+'.lean')
            if expected_sha and sha(source)!=expected_sha:raise RuntimeError(f'{name} source mismatch')
            cmd=['lean','-o',name+'.olean',source.name]
            path=receipts/(name+'.log')
            with path.open('w') as log:
                p=subprocess.run(cmd,cwd=work,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=3600)
            output=path.read_text()
            axioms={a.strip() for match in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',output)
                    for a in match.split(',') if a.strip()}
            allowed={'propext','Classical.choice','Quot.sound'}
            ok=(p.returncode==0 and 'sorryAx' not in output and "'sorry'" not in output
                and expected_axiom in output and axioms <= allowed)
            detail={'module':name,'command':cmd,'source_sha256':sha(source),'stdout_sha256':sha(path),
                    'exit_status':p.returncode,'expected_axiom_declaration':expected_axiom,'reported_axioms':sorted(axioms),'verified':ok}
            (receipts/(name+'.json')).write_text(json.dumps(detail,indent=2)+'\n')
            print(name, 'accepted' if ok else 'failed', flush=True)
            if not ok:raise RuntimeError(f"{name} failed: {output[-1600:]}")
            return detail
        compile_module('PositiveCases','CageWitness.Examples.T2Transpose.cubic')
        compile_module('PositivePacked','CageWitness.Packed.supports_of_mem')
        def run(row):return compile_module(row['module'],f"CageWitness.Packed.{row['module']}.supports",row['sha256'])
        with ThreadPoolExecutor(max_workers=2) as pool:records=list(pool.map(run,manifest))
        summary={'status':'KERNEL_POSITIVE_WITNESSES_VERIFIED','count':1532,'by_model':inv['by_model'],'shards':len(records),
                 'declared_source_sha256':inv['payload_sha256'],'lean':lean,'formal':formal,'mathlib':mathlib}
        (receipts/'accepted.json').write_text(json.dumps(summary,indent=2)+'\n')
        print(json.dumps(summary),flush=True)
if __name__=='__main__':
    main()

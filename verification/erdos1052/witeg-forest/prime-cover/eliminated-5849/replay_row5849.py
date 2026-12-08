"""Cold-compile every bundled Lean dependency and replay the final theorem.

The output directory must be initially empty. Each command and its exit code are
written immediately. The only external dependency is the official pinned Lean release.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import time


def digest(data):return hashlib.sha256(data).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('--bin-dir',type=Path,required=True)
    parser.add_argument('--lean-stdlib',type=Path,help='Optional byte-identical mirror of the stock Init modules for read-only staging.')
    parser.add_argument('--independent-all',action='store_true',help='Also replay each intermediate module with leanchecker.')
    args=parser.parse_args(); out=args.output.resolve(); out.mkdir(parents=True,exist_ok=True)
    if any(out.iterdir()):raise ValueError('expected empty output directory')
    suite=(out/'modules'); suite.mkdir(); bindir=args.bin_dir.resolve()
    lean=bindir/'lean'; checker=bindir/'leanchecker'
    env={**os.environ,'LEAN_NUM_THREADS':'1','PATH':str(bindir)+os.pathsep+os.environ['PATH'],
         'LEAN_PATH':str(suite)+(os.pathsep+str(args.lean_stdlib.resolve()) if args.lean_stdlib else '')}
    with tarfile.open(args.archive,'r:gz') as tar:
        members=tar.getmembers(); raw={}
        for m in members:
            if not m.isfile() or Path(m.name).name!=m.name or m.name in raw:raise ValueError(m.name)
            raw[m.name]=tar.extractfile(m).read()
    manifest=json.loads(raw.pop('manifest.json')); entries=manifest['modules']; seen=set()
    assert set(raw)=={m['module']+'.lean' for m in entries}
    for m in entries:
        name=m['module']; assert name not in seen and set(m['dependencies'])<=seen;seen.add(name)
        f=name+'.lean'; assert digest(raw[f])==m['sha256'];(suite/f).write_bytes(raw[f])
    version=subprocess.check_output([str(lean),'--version'],env=env,text=True).strip()
    assert manifest['lean_version'] in version and manifest['lean_commit'] in version
    (out/'inputs.json').write_text(json.dumps(dict(lean=version,archive_sha256=digest(args.archive.read_bytes()),modules=len(entries),target=manifest['target']),indent=2)+'\n')
    receipts=(out/'commands.jsonl').open('w',buffering=1)
    def run(module,kind,cmd,attempt=1):
        started=time.monotonic(); result=subprocess.run(cmd,cwd=suite,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        r=dict(module=module,kind=kind,attempt=attempt,command=[Path(cmd[0]).name,*cmd[1:]],exit_code=result.returncode,
               elapsed_seconds=round(time.monotonic()-started,3),stdout=result.stdout)
        if result.returncode==0 and kind=='compile': r['olean_sha256']=digest((suite/(module+'.olean')).read_bytes())
        receipts.write(json.dumps(r,separators=(',',':'))+'\n');print(module,kind,result.returncode,flush=True)
        if result.returncode in (-9, 137) and attempt < 3:
            return run(module, kind, cmd, attempt+1)
        if result.returncode: raise RuntimeError(module+': '+result.stdout[-1600:])
        return result.stdout
    for m in entries:
        name=m['module']; run(name,'compile',[str(lean),'-j1','-DElab.async=false','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
        if args.independent_all: run(name,'replay',[str(checker),'-v',name])
    target=manifest['target']; run(target,'replay',[str(checker),'-v',target]); audit=suite/'FinalAxiomAudit.lean'
    declarations = manifest.get('audit_declarations', [target+'.hidden_mass', target+'.excludes'])
    audit.write_text('import '+target+'\n'+''.join('#print axioms '+dec+'\n' for dec in declarations))
    evidence = run(target,'axioms',[str(lean),'-j1','-DElab.async=false','-DwarningAsError=true',audit.name])
    import re
    for dec in declarations:
        report = re.search(r"'"+re.escape(dec)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", evidence)
        assert report, (dec, evidence)
        assert {item.strip() for item in (report[1] or '').split(',') if item.strip()} <= {
            'propext', 'Classical.choice', 'Quot.sound'
        }
    (out/'verified.json').write_text(json.dumps(dict(status='kernel-checked',target=target,compiled_modules=len(entries),lean=version,archive_sha256=digest(args.archive.read_bytes()),axioms=evidence),indent=2)+'\n')

if __name__=='__main__':main()

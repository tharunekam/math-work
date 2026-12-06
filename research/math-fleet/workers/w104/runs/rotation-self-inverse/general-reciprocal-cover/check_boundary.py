"""Check the abstract counting core and closed arithmetic only."""
from pathlib import Path
import os,sys,shutil,subprocess,re,json,hashlib
root=Path(os.environ['GITHUB_WORKSPACE'])
out=root/'anchor-evidence/boundary-core';out.mkdir(parents=True,exist_ok=True)
src=Path(__file__).resolve().parent/'BoundaryCore.lean'
work=out/'objects';work.mkdir(exist_ok=True)
target=work/'BoundaryCore.lean';shutil.copyfile(src,target)
names=['boundary_ratio_eq','rank_two_28','rank_two_32','rank_two_44','rank_three_36']
prefix='MathFleet.W104.ReciprocalCover.'
(work/'Reimport.lean').write_text('import BoundaryCore\n'+''.join('#print axioms '+prefix+x+'\n' for x in names))
prior=[str(Path(x).resolve()) for x in os.environ.get('LEAN_PATH','').split(os.pathsep) if x]
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(work),*prior])
version=subprocess.check_output(['lean','--version'],text=True).strip()
assert '4.33.1' in version
records=[]
for module in ['BoundaryCore','Reimport']:
    s=work/(module+'.lean');obj=s.with_suffix('.olean')
    proc=subprocess.run(['lean','-j1','-o',str(obj),str(s)],cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=proc.stdout;(out/(module+'.log')).write_text(log)
    audits=list(re.finditer(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",log,re.M))
    ok=proc.returncode==0 and obj.is_file() and obj.stat().st_size>0 and all(t not in log for t in ['warning:','error:','sorryAx'])
    ok=ok and len(audits)==len(names) and {a.group(1) for a in audits}=={prefix+x for x in names}
    for a in audits:
        ok=ok and {x.strip() for x in (a.group(2) or '').split(',') if x.strip()}<={'propext','Quot.sound','Classical.choice'}
    records.append(dict(module=module,accepted=bool(ok),sha256=hashlib.sha256(s.read_bytes()).hexdigest(),axioms=[a.group(0).strip() for a in audits]))
    (out/'result.json').write_text(json.dumps(dict(commit=os.environ['GITHUB_SHA'],lean=version,scope='algebraic boundary residue and closed genus arithmetic only; no formal curve or canonical H4',accepted=bool(ok and module=='Reimport'),records=records),indent=2)+'\n')
    print(module,ok,flush=True)
    if not ok:raise RuntimeError(log[-6000:])

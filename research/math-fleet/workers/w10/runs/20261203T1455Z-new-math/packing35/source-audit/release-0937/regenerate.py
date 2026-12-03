"""Regenerate the six proofs from nothing and check them against the published geometry and hashes."""
from pathlib import Path
import json,subprocess,sys,shutil
from replay import data_for,prepare,digest
from trim import trim
root=Path(__file__).resolve().parent
if len(sys.argv)!=2:raise SystemExit('python -B regenerate.py /path/to/cadical')
solver=str(Path(shutil.which(sys.argv[1]) or sys.argv[1]).resolve(strict=True))
subprocess.run(['node','project-three.mjs','17'],cwd=root,check=True)
refs=json.loads((root/'fixed-hashes.json').read_bytes())
for name,ref in refs.items():
    cnf=prepare(name,data_for(name))
    assert digest(cnf)==ref['cnf_sha256'],name
    raw=cnf.with_suffix('.lrat')
    cmd=[solver,'-c','350000','--seed=0','--quiet','--lrat','--no-binary',str(cnf),str(raw)]
    with (cnf.parent/(name+'-solver.log')).open('wb') as f:
        status=subprocess.run(cmd,cwd=root,stdout=f,stderr=subprocess.STDOUT).returncode
    if status!=20:raise RuntimeError(f'{name} solver exit {status}, expected 20')
    result=trim(raw,cnf,root/'proofs'/(name+'.lrat.xz'))
    for k in ('cnf_sha256','proof_sha256','retained'):
        if result[k]!=ref[k]:raise RuntimeError(f'{name} differs from pinned result for {k}; use CaDiCaL 2.1.2')
subprocess.run([sys.executable,'-B',str(root/'replay.py')],cwd=root,check=True)

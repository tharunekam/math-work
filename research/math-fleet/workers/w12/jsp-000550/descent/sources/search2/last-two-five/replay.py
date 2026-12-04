"""Replay the packet. Optional flags also regenerate native arithmetic and integrations."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
here=Path(__file__).resolve().parent
general=here.parents[1]/'general'
args=argparse.ArgumentParser()
args.add_argument('--gp',type=Path)
args.add_argument('--integrals',action='store_true')
a=args.parse_args()
env=dict(os.environ)
if a.gp:
    a.gp=a.gp.resolve()
    env['LD_LIBRARY_PATH']=str(a.gp.parent.parent/'lib/x86_64-linux-gnu')
def execute(cmd,receipt=None,cwd=here,allow_progress=False):
    out=subprocess.run(list(map(str,cmd)),cwd=cwd,env=env,capture_output=True)
    if out.returncode or (out.stderr and not allow_progress):
        raise RuntimeError((cmd,out.stderr.decode(),out.stdout[:500]))
    if receipt is not None:assert out.stdout==receipt.read_bytes(),str(receipt)
for task in ['geometry','heights','cutoff','terminal']:
    execute([sys.executable,task+'.py'],here/(task+'.json'))
with tempfile.TemporaryDirectory() as td:
    td=Path(td)
    for fn in ['endomorphism_check.py','jacobian_rank_lower.py','verify_jacobian_rank_lower.py']:
        shutil.copyfile(general/fn,td/fn)
    execute([sys.executable,td/'endomorphism_check.py'],cwd=td)
    assert (td/'endomorphism_check.json').read_bytes()==(general/'endomorphism_check.json').read_bytes()
    if a.integrals:
        binary=td/'taylor'
        execute(['g++','-O3','-std=c++17',here.parents[1]/'c/ratio2-real-periods/taylor.cpp','-lgmpxx','-lgmp','-o',binary])
    for case,nd in [(3,12000),(43,18000)]:
        cd=here/f'r{case}'
        for stage in ['large','small']:
            execute([sys.executable,'lattice.py',case,stage],cd/f'{stage}.json')
        if a.gp:
            execute([sys.executable,'native.py','--case',case,'--gp',a.gp])
            execute([sys.executable,'projective.py','--ratio',case,'--gp',a.gp],cd/'projective.json')
            for script in ['torsion','trace']:
                execute([a.gp,'-fq','-s','200M',cd/'parameters.gp',here/f'{script}.gp'],cd/f'{script}.txt')
        if a.integrals:
            args=['3'] if case==3 else []
            execute([sys.executable,cd/'integrate.py',*args,'--digits',512],cd/'periods512.json')
            for flag in [[],['--cross-check']]:
                execute([sys.executable,cd/'fast_integrate.py',*args,'--digits',nd,'--binary',binary,'--workers',3,*flag],cd/f'periods{nd}.json',allow_progress=True)
print(json.dumps({'archimedean_center_bound_lt':10**13,'signed_determinants':{'3':-1,'4/3':3},
      'binomial_input_indices_at_least_5':{'4/3':[[19,20]],'3':[]}},indent=2))

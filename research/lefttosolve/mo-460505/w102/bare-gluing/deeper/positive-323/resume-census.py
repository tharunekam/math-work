"""Resume a bounded census wave only while there is unfinished scientific work."""
from pathlib import Path
import json
import os
import subprocess
import sys

FOLDER='research/lefttosolve/mo-460505/w102/bare-gluing/deeper'
BASE=FOLDER+'/results/25dcce1340f4c68e'
ROOTS={211,219,248,249,257,291,293,294,296,302,323}
REF='refs/heads/research/math-fleet/w102'


def state():
    subprocess.run(['git','fetch','--quiet','--no-tags','--depth=1','origin',REF],check=True)
    tip=subprocess.check_output(['git','rev-parse','FETCH_HEAD'],text=True).strip()
    def read(path):
        cmd=subprocess.run(['git','show',tip+':'+path],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
        return json.loads(cmd.stdout) if cmd.returncode==0 else None
    coord=read(FOLDER+'/coordination.json')
    if coord is not None and coord.get('scope')!='W102 bare first-host continuation':
        raise ValueError('Invalid coordination scope')
    paused=set(coord['pause_roots']) if coord else set()
    files=subprocess.check_output(['git','ls-tree','-r','--name-only',tip,'--',BASE],text=True).splitlines()
    unfinished=[]
    for root in sorted(ROOTS-paused):
        bare=read(BASE+f'/bare-{root:03d}.json')
        if bare is None or (bare['status']=='UNRESOLVED' and BASE+f'/host-{root:03d}-summary.json' not in files):
            unfinished.append(root)
    return len(files),unfinished


if __name__=='__main__':
    if os.environ['GITHUB_REPOSITORY']!='tharunekam/math-work' or os.environ['GITHUB_REF']!=REF:
        raise ValueError('Unexpected repo/ref')
    before,open_before=state()
    if open_before:
        subprocess.run([sys.executable,FOLDER+'/advance.py'],check=True)
    after,open_after=state()
    more=bool(open_after) and after>before
    print('Durable file count',before,'->',after,'remaining active root IDs',open_after,'continue',more,flush=True)
    with Path(os.environ['GITHUB_OUTPUT']).open('a') as stream:
        print('more='+str(more).lower(),file=stream)

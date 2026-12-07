"""Rebuild all nine intermediate files and verify the full reduced set of 1,008 labelled orbits."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile,shutil
root=Path(__file__).resolve().parent
logs=[]
def run(*args,wd):
 proc=subprocess.run(args,cwd=wd,capture_output=True,text=True,check=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1'})
 logs.append(dict(command=list(args),stdout=proc.stdout.strip(),stderr=proc.stderr.strip()))
with tempfile.TemporaryDirectory() as tmp:
 wd=Path(tmp)
 for name in ['layouts-284.py','forms-284.py','prepare-isotropic-284.py','isotropic-284.cpp','canonical-284.py','pivot-284.py','line-lift-284.py','symmetry-284.py']:
  shutil.copyfile(root/name,wd/name)
 run(sys.executable,'layouts-284.py',wd=wd)
 run(sys.executable,'prepare-isotropic-284.py',wd=wd)
 run('c++','-std=c++17','-O2','isotropic-284.cpp','-o','runner',wd=wd)
 run('./runner','max-isotropic-284.txt',wd=wd)
 assert logs[-1]['stdout'].splitlines()[-1]=='all 1751118 1158846 29728 10432 640'
 for name in ['canonical-284.py','pivot-284.py','line-lift-284.py','symmetry-284.py']:run(sys.executable,name,wd=wd)
 s=json.loads((wd/'symmetry-284.json').read_text())
 assert len(s)==7 and sum(len(c['pairs']) for c in s)==1008 and all(n==48 for c in s for a,b,n in c['pairs'])
 hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in wd.glob('*') if p.name.endswith(('.json','.txt'))}
 print(json.dumps(dict(active_histogram=[9,1,23,4],stats=json.loads((wd/'line-lift-284.json').read_text())['stats'],section_orbits=1008,sha256=hashes,commands=logs),indent=2))

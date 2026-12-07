"""Check the local signed reduction using the Witt-graph parametrization instead of ambient row enumeration."""
import hashlib,json,os,runpy,shutil,subprocess,sys,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
names=['layouts-284.py','forms-284.py','prepare-isotropic-284.py','witt-input-284.py','witt-284.cpp','canonical-284.py']
with tempfile.TemporaryDirectory() as name:
 d=Path(name)
 for n in names:shutil.copyfile(here/n,d/n)
 os.chdir(d)
 records=[]
 def run(*args):
  p=subprocess.run(args,check=True,text=True,capture_output=True,env={**os.environ,'OPENBLAS_NUM_THREADS':'1'})
  records.append(dict(command=list(args),exit=p.returncode,stdout=p.stdout));return p.stdout
 run(sys.executable,'layouts-284.py');run(sys.executable,'prepare-isotropic-284.py');run(sys.executable,'witt-input-284.py')
 run('c++','-std=c++17','-O1','-fno-inline','-Wall','-Wextra','-Werror','witt-284.cpp','-o','witt-search')
 lines=run('./witt-search','witt-models-284.txt','witt-points.txt')
 assert lines.splitlines()[-1]=='classified 2950764 physically-possible 640'
 g=runpy.run_path('canonical-284.py');points=set()
 for l in Path('witt-points.txt').read_text().splitlines():
  s,m,n,d,*vec=map(int,l.split());points.add((s,n,g['canonical'](tuple(vec))))
 encoded=(json.dumps([dict(shape=s,negative=n,points=p) for s,n,p in sorted(points)])+'\n').encode()
 assert len(points)==320
 s=hashlib.sha256(encoded).hexdigest()
 expected='13f01a05050b4c7eac78dc125eb7bfbacf8f8b04ad75c421c4f371e231588319'
 assert s==expected
 print(json.dumps(dict(method='Witt decomposition, graph of alternating form and anisotropic coordinate',normalized_physical_rows=320,sha256=s,commands=records),indent=2))

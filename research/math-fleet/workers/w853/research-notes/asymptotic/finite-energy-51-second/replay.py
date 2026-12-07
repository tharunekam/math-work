"""Regenerate the four additional complete n=51 energy shells on the frozen first packet."""
from pathlib import Path
import argparse,gzip,hashlib,json,shutil,subprocess,tarfile,tempfile
H=Path(__file__).resolve().parent
arg=argparse.ArgumentParser()
arg.add_argument('--base',type=Path,default=H.parent/'finite-energy-51-first')
arg.add_argument('--work',type=Path)
arg.add_argument('--part',choices=['all','direct','rules','graph','audit'],default='all')
arg.add_argument('--site-proof',type=Path,help='directory of the audited finite-site geometry helpers')
args=arg.parse_args();base=args.base.resolve();work=args.work.resolve() if args.work else Path(tempfile.mkdtemp(prefix='order51-second-'));work.mkdir(exist_ok=True,parents=True);(work/'saved').mkdir(exist_ok=True);saved=work/'saved'
def run(a):subprocess.run(a,cwd=work,check=True)
def node(f,*args):run(['node','--max-old-space-size=260',f,*map(str,args)])
# The first certificate supplies source and immutable input in this archive.
with tarfile.open(base/'derivation-51.tar.gz') as arc:
 assert all(m.isfile() and not m.name.startswith('/') and '..' not in Path(m.name).parts for m in arc.getmembers());arc.extractall(work,filter='data')
for p in base.iterdir():
 if p.suffix in ('.js','.py','.cpp','.json') and p.name!='index.json':shutil.copyfile(p,work/p.name)
for p in H.iterdir():
 if p.suffix in ('.js','.cpp','.py','.json') and p.name not in ('index.json','replay.py'):shutil.copyfile(p,work/p.name)
if args.site_proof:
 for p in args.site_proof.glob('*.js'):
  if p.name in ('interpolation-shape.js','finite-site-shape.js','finite-site-shape-lower.js'):shutil.copyfile(p,work/'research-notes/asymptotic'/p.name)
if args.part in ('direct','graph','all'):
 run(['python3','pack-complete.py']);run(['python3','pack-edge.py'])
if args.part in ('direct','all'):
 (work/'passing-shells.json').write_bytes((H/'scalar-shells.json').read_bytes())
 for r in json.loads((H/'scalar-shells.json').read_bytes()):node('replay-scalar.js',r['L'])
if args.part in ('rules','graph','all'):
 files=sorted(H.glob('branch-forms-54-part-*.json'))
 assert len(files)==10 and sum(len(json.loads(p.read_bytes())) for p in files)==150
 for p in files:shutil.copyfile(p,saved/p.name)
 if args.part in ('rules','all'):node('derive-branch-rule.js',54,*files)
 run(['python3','build-rules.py','54']);assert (saved/'rules-54.txt').read_bytes()==(H/'rules-54-first.txt').read_bytes()
if args.part in ('graph','all'):
 node('prepare-planes.js');node('edge-local.js')
 a=json.loads((saved/'edge-54.json').read_bytes());assert {k:a[k] for k in ['n','L','mode','local','cuts']}==json.loads(gzip.decompress((H/'edge-local-54.json.gz').read_bytes()))
 node('features51.js',54,'edge');run(['g++','-std=c++17','-O3','conditional-edge.cpp','-o','conditional-edge']);run(['g++','-std=c++17','-O3','fixed-law51.cpp','-o','fixed-law51'])
 run(['python3','run-conditional.py','54','edge','56868','723492']);run(['python3','check-conditional.py','54','edge','12'])
 assert json.loads((saved/'fixed-conditional-edge-54.json').read_bytes())==json.loads((H/'fixed-conditional-edge-54.json').read_bytes())
 assert (saved/'conditional-edge-54.log').read_bytes()==(H/'conditional-edge-54.log').read_bytes()
 raw=hashlib.sha256();count=0
 with gzip.open(saved/'conditional-edge-54.out.gz','rb') as f:
  for s in f:raw.update(s);count+=1
 v=json.loads((H/'stream-54.json').read_bytes());assert (raw.hexdigest(),count)==(v['sha256'],v['records']);print('validated raw leaf stream',count,raw.hexdigest())
if args.part in ('audit','all'):
 audit=subprocess.check_output(['node','--max-old-space-size=260','small-audit-coupled.js'],cwd=work);assert json.loads(audit)==json.loads((H/'small-audit-coupled.json').read_bytes());print('subset permanent audit passed',flush=True)
if args.work is None:shutil.rmtree(work)

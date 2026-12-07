"""Reconstruct the original-order scalar, geometry, graph and quota-law checks."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,shutil,subprocess,tarfile,tempfile
HERE=Path(__file__).resolve().parent
args=argparse.ArgumentParser()
args.add_argument('--geometry-source',type=Path,default=HERE.parent,help='directory containing the three finite-site geometry modules')
args.add_argument('--work',type=Path,help='reuse an extracted work directory')
args.add_argument('--part',choices=['all','geometry','audit','shells'],default='all')
args.add_argument('--energy',type=int,nargs='*');args=args.parse_args()
work=args.work.resolve() if args.work else Path(tempfile.mkdtemp(prefix='w853-51-first-'))
work.mkdir(exist_ok=True,parents=True);(work/'saved').mkdir(exist_ok=True)
for f in HERE.iterdir():
 if f.suffix in ('.py','.js','.cpp','.json') and f.name!='index.json':shutil.copyfile(f,work/f.name)
with tarfile.open(HERE/'derivation-51.tar.gz','r:gz') as t:
 assert all(m.isfile() and not m.name.startswith('/') and '..' not in Path(m.name).parts for m in t.getmembers());t.extractall(work,filter="data")
asym=work/'research-notes/asymptotic'
if args.part in ('all','geometry'):
 for name,digest in {'interpolation-shape.js': 'd54e410e9cb593a0bd954212c8005d6f4506f63346985525ae6636b64b34c12e', 'finite-shape-lower-sites.js': '904e69e273aa2315a862e6107011bcb908ce8116ff39515bee22cfef253b4c12', 'finite-shape-sites.js': '3a440c92efa3cfb5fc406f1341ec01e5b99a46bbfc52915a057cab1ebf2052c7'}.items():
  src=args.geometry_source/name
  assert hashlib.sha256(src.read_bytes()).hexdigest()==digest, 'finite site geometry module: '+name
  shutil.copyfile(src,asym/name)

def run(argv,cwd=work):
 a=subprocess.run(argv,cwd=cwd,text=True,stdout=subprocess.PIPE,check=True);return a.stdout
def node(f,*args,cwd=work):return run(['node','--max-old-space-size=280',f,*map(str,args)],cwd)
def record(f):return json.loads((HERE/f).read_bytes())
def same(f,a):assert a==record(f),f
if args.part in ['all','geometry']:
 node('setup-domain.js',cwd=asym);same('range.json',json.loads(node('range-kernels.js',cwd=asym)));same('calibration.json',json.loads(node('calibrate-domain53.js',cwd=asym)))
 for f,opts in [('prepare-lower.js',[51,51]),('make-medium53.js',[51,51]),('build-lattice-prices.js',[]),('expose-energy-costs.js',[]),('static55.js',[])]:
  node(f,*opts,cwd=asym)
 same('geometry-setup.json',json.loads(node('check-overlay-domain.js',cwd=asym)));assert json.loads(node('common-proposals55.js',cwd=asym))['orders']==[51]
 block=json.loads(node('block-without-capacity.js',51,cwd=asym));(asym/'block-baseline-51.json').write_text(json.dumps(block))
 node('build-block-capacity-join.js',cwd=asym);same('continuous.json',json.loads(node('high-reflected51.js',cwd=asym)))
 same('static.json',json.loads((asym/'high-capacity-58.json').read_bytes()));same('reflection-ladder.json',json.loads((asym/'reflection-ladder51.json').read_bytes()))
 print('geometry verified',flush=True)
if args.part in ['all','audit']:
 same('conditioned-gram-audit.json',json.loads(node('audit-conditioned-gram.js')));print('24,924 independent path checks passed',flush=True)
if args.part in ['all','shells']:
 run(['python3','pack-complete.py']);run(['python3','pack-edge.py'])
 rows=record('passing-shells.json');selection={r['L'] for r in rows} if args.energy is None else set(args.energy)
 assert selection<=set(r['L'] for r in rows)
 if any(r['method']=='graph' and r['L'] in selection for r in rows):
  node('prepare-planes.js');run(['g++','-O3','-std=c++17','enum51.cpp','-o','enum51']);run(['g++','-O3','-std=c++17','fixed-law51.cpp','-o','fixed-law51'])
 for r in rows:
  L=r['L']
  if L not in selection:continue
  scalar=json.loads(node('replay-scalar.js',L))
  if r['method']=='graph':
   node('features51.js',L,'local')
   run(['python3','run-graph51.py',str(L),'local',str(r['seen']+1),str(r['visits']+1)])
   run(['python3','fixed-law-replay51.py',str(L),'local','12'])
   raw=json.loads((work/'saved'/f'fixed-local-{L}.json').read_bytes());assert raw['unproved']==0 and raw['seen']==r['seen']
   assert tuple(map(int,raw['enumeration'][1:]))==(r['visits'],r['seen'],0,r['directions'],r['cells'])
   if r['seen']:assert raw['positiveLogFloor']==r['logLower']
   with gzip.open(work/'saved'/f'enum-local-{L}.out.gz','rb') as stream:
    sha=hashlib.sha256()
    while block:=stream.read(65536):sha.update(block)
   assert sha.hexdigest()==r['sha256'];scalar.update(seen=r['seen'],visits=r['visits'],sha256=sha.hexdigest())
  print(json.dumps(scalar,separators=(',',':')),flush=True)
if args.work is None:shutil.rmtree(work)

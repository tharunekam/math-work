"""Reconstruct the certified, corrected order-51 members on their source inputs."""
from pathlib import Path
import argparse,gzip,hashlib,json,shutil,subprocess,tarfile,tempfile
h=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--first',type=Path,default=h.parent/'finite-energy-51-first')
ap.add_argument('--second',type=Path,default=h.parent/'finite-energy-51-second')
ap.add_argument('--work',type=Path);ap.add_argument('--part',choices=['all','tables','audit','shells','rules'],default='all')
ap.add_argument('--energy',type=int,nargs='*');a=ap.parse_args();b=a.first.resolve();c=a.second.resolve();w=a.work.resolve() if a.work else Path(tempfile.mkdtemp(prefix='w853-51-repaired-'))
w.mkdir(exist_ok=True,parents=True);(w/'saved').mkdir(exist_ok=True);sd=w/'saved'
with tarfile.open(b/'derivation-51.tar.gz') as ar:
 assert all(m.isfile() and not m.name.startswith('/') and '..' not in Path(m.name).parts for m in ar.getmembers());ar.extractall(w,filter='data')
for root in [b,c,h]:
 for f in root.iterdir():
  if f.suffix in ('.py','.js','.cpp','.json') and f.name not in ['index.json','replay.py']:shutil.copyfile(f,w/f.name)
asym=w/'research-notes/asymptotic'
for name in ['finite-shape-sites.js','finite-shape-lower-sites.js','interpolation-shape.js']:shutil.copyfile(h/name,asym/name)
def run(v,stdout=None):
 return subprocess.run(v,cwd=w,stdout=stdout,check=True)
def node(f,*s,stdout=None):return run(['node','--max-old-space-size=260',f,*map(str,s)],stdout)
def data(f):return json.loads(Path(f).read_bytes())
def make_table(name,generator):
 dest=w/name
 if dest.exists() and hashlib.sha256(dest.read_bytes()).hexdigest()==tab[name]:return
 temp=dest.with_suffix('.pending')
 with temp.open('wb') as o:node(generator,110,stdout=o)
 assert hashlib.sha256(temp.read_bytes()).hexdigest()==tab[name],name;temp.replace(dest)
tab=data(h/'table-hashes.json')
if a.part in ['all','tables','audit','shells']:
 for name,f in [('schatten-lags51.json','schatten-lags51.js'),('cumulative-lags51.json','cumulative-lags51.js'),('reflected-lag51.json','reflected-lag51.js')]:make_table(name,f)
if a.part in ['all','audit']:
 run(['g++','-std=c++17','-O3','audit-lag-dp51.cpp','-o','audit-lag-dp51'])
 with subprocess.Popen(['node','prepare-lag-audit51.js','110'],cwd=w,stdout=subprocess.PIPE) as proc:
  result=subprocess.check_output([str(w/'audit-lag-dp51')],stdin=proc.stdout,cwd=w);proc.stdout.close();assert proc.wait()==0
 assert json.loads(result)==data(h/'independent-lag-audit.json');print(result.decode().strip(),flush=True)
if a.part in ['all','rules']:
 files=sorted(c.glob('branch-forms-54-part-*.json'));assert len(files)==10
 for src in files:
  for row in data(src):
   single=w/'one-prefix.json';single.write_text(json.dumps([row]));node('derive-branch-rule.js',54,single,stdout=subprocess.DEVNULL)
  print('derived',src.name,flush=True)
if a.part in ['all','shells']:
 run(['python3','pack-complete.py']);run(['python3','pack-edge.py']);rows=data(h/'repairs.json')
 selected={r['L'] for r in rows} if a.energy is None else set(a.energy);assert selected<={r['L'] for r in rows}
 if any(r['L'] in selected and r['method']=='graph' for r in rows):
  node('prepare-planes.js')
  for source in ['conditional-edge','conditional-past','fixed-law51']:run(['g++','-std=c++17','-O3',source+'.cpp','-o',source])
 for r in rows:
  l=r['L']
  if l not in selected:continue
  node('compare-shell.js',l)
  if r['method']!='graph':continue
  tag=r['tag']
  if r['edge']:
   for f in c.glob('branch-forms-54-part-*.json'):shutil.copyfile(f,sd/f.name)
   run(['python3','build-rules.py',str(l)]);assert (sd/f'rules-{l}.txt').read_bytes()==(c/'rules-54-first.txt').read_bytes()
  else:(sd/f'rules-{l}.txt').write_text('0\n')
  node('features51.js',l,tag);rr=r['receipt'];run(['python3','run-conditional.py',str(l),tag,str(rr['seen']+1),str(int(rr['enumeration'][1])+1)])
  run(['python3','check-conditional.py',str(l),tag,'12'])
  assert data(sd/f'fixed-conditional-{tag}-{l}.json')==rr;assert (sd/f'conditional-{tag}-{l}.log').read_text()==r['log']
  digest=hashlib.sha256();size=0
  with gzip.open(sd/f'conditional-{tag}-{l}.out.gz','rb') as f:
   for line in f:size+=1;digest.update(line)
  assert size==rr['seen'] and digest.hexdigest()==r['sha256'];print('validated',l,size,digest.hexdigest(),flush=True)
if a.work is None:shutil.rmtree(w)

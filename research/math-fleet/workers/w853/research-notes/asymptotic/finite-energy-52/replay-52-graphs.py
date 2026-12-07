"""Reconstruct directed feature bounds and independently replay a selected energy."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,gzip,json,os,subprocess,tarfile
p=Path(__file__).resolve().parent
cli=argparse.ArgumentParser();cli.add_argument('energy',type=int,nargs='*',default=list(range(50,82,2)));cli.add_argument('--both',action='store_true');a=cli.parse_args()
with TemporaryDirectory() as t:
 w=Path(t)
 for name in ['order-52-first-data.tar.gz','order-52-feature-data.tar.gz']:
  with tarfile.open(p/name) as f:f.extractall(w,filter='data')
 def run(*args):subprocess.run(list(map(str,args)),cwd=w,check=True)
 for src in ['edge-enum52','node-enum52','fixed-law52']:run('c++','-O3','-std=c++17',src+'.cpp','-o',src)
 summary=json.loads((p/'cutoff-52-first.json').read_text())
 for L in a.energy:
  stem='edge' if 56<=L<=66 else 'local';key=f'{stem}-{L}'
  r=next(x for x in summary['enumerated'] if x['L']==L)
  run('python3','run-graph52.py',L,stem,r['leaves']+1,r['visits']+1)
  run('python3','fixed-law-replay52.py',L,stem,12)
  raw=json.loads((w/f'saved/fixed-{key}.json').read_text())
  import hashlib
  with gzip.open(w/f'saved/enum-{key}.out.gz','rb') as f:
   h=hashlib.file_digest(f,'sha256').hexdigest()
  assert h==r['streamSha256'] and raw['seen']==r['leaves'] and raw['unproved']==0
  if raw['seen']:assert raw['positiveLogFloor']==r['logLowerUnits']
  if a.both:run('node','--max-old-space-size=210','audit-stream52.js',L,stem)
 run('python3','audit-fixed52.py',*a.energy)

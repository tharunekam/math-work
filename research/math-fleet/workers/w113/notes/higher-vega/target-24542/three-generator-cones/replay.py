"""Regenerate the three original cones and check exact equality throughout every ray triangle."""
import hashlib,json,lzma,os,subprocess,tempfile
from pathlib import Path
source=Path(__file__).resolve().parent
def digest(path):
 with path.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
with tempfile.TemporaryDirectory() as directory:
 work=Path(directory)
 run=lambda *a,**k:subprocess.run(a,check=True,**k)
 run('node',source.parent/'two-generator-cones'/'emit-original-rays.mjs',work)
 exe=work/'verify';run(os.environ.get('CXX','c++'),'-std=c++20','-O3','-UNDEBUG',source/'verify-triangles.cpp','-o',exe)
 receipts=json.loads((source/'triangle-coverage.json').read_bytes())
 for root,check in receipts.items():
  capacities=work/('rays-'+root+'.txt');assert digest(capacities)==check['rays_sha256']
  generated=[]
  for kind in ('palette','exceptions'):
   archive=source/(root+'-'+kind+'.xz');target=work/(root+'-'+kind+'.bin')
   assert digest(archive)==check[kind+'_xz_sha256']
   with lzma.open(archive,'rb')as dec,target.open('wb')as out:
    while block:=dec.read(1024*1024):out.write(block)
   assert digest(target)==check[kind+'_raw_sha256'];generated.append(target)
  terms=run(exe,capacities,*generated,stdout=subprocess.PIPE,text=True).stdout.split()
  assert terms[::2]==['generators','palette','direct','split','folded','total']
  report=dict(zip(terms[::2],map(int,terms[1::2])))
  assert report==check['coverage']
  n=report['generators'];assert report['total']==n*(n-1)*(n-2)//6
  print(root,report,flush=True)

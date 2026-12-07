"""Rebuild the complete seven-pair rank-six obstruction from the signed isotropic systems."""
from pathlib import Path
import argparse,base64,hashlib,json,lzma,os,runpy,shutil,subprocess,sys,tempfile
R=Path(__file__).resolve().parent
def run(*args,log=None):
 with open(log or os.devnull,'wb')as f:subprocess.run(args,stdout=f,check=True)
def main():
 p=argparse.ArgumentParser();p.add_argument('signed_inputs',type=Path);p.add_argument('--cold',action='store_true');a=p.parse_args();source=a.signed_inputs.resolve()
 with tempfile.TemporaryDirectory()as tmp:
  os.chdir(tmp)
  for f in ['isotropic-r6.txt','isotropic-r7.txt','signed-subsystems.json','unique-signed-hosts.txt']:shutil.copyfile(source/f,f)
  for f in ['choose-image-domain.py','check-seven-census.py','projective-labelled-images.py']:shutil.copyfile(R/f,f)
  run(sys.executable,'choose-image-domain.py','isotropic-r6.txt','all-rank-six-seven.txt','7')
  lib=runpy.run_path('check-seven-census.py');models=list(lib['models'](Path('all-rank-six-seven.txt')))
  for tag,pred in [('rank-restricted',lambda r:r<=10),('seven-r6-R11-0000.in',lambda r:r==11)]:
   Path(tag).write_text(''.join(s+'\n'for _,data,ss in models if pred(data[0])for s in ss))
  idx=json.loads((R/'seven-results.json').read_text());pack=lzma.decompress(base64.b64decode((R/'seven-results.xz.b64').read_bytes()));at=0
  for e in idx:
   b=pack[at:at+e['bytes']];assert hashlib.sha256(b).hexdigest()==e['sha256'];at+=len(b)
   dst=Path(e['path']);assert not dst.is_absolute()and '..'not in dst.parts;dst.parent.mkdir(exist_ok=True,parents=True);dst.write_bytes(b)
  assert at==len(pack);lib['main']()
  if not a.cold:return
  for n in ['six-radial-census','stream-radial','project-eight-full','inside-eight-full','eighteen-image-small-domain']:
   run('c++','-O3','-std=c++17',str(R/(n+'.cpp')),'-o',n)
  run('./six-radial-census','rank-restricted','fresh-representatives',log='fresh-small')
  assert not Path('fresh-representatives').read_bytes()
  expected={}
  for f in ['seven-R8-exact.tsv','seven-R9-0000.tsv',*(f'seven-six-lane-{i}/results.tsv'for i in range(3))]:
   for s in Path(f).read_text().splitlines():
    t=tuple(map(int,s.split()))
    if len(t)==8:expected[t[:2]]=t
  got=[tuple(map(int,s.split()))for s in Path('fresh-small').read_text().splitlines()if len(s.split())==8]
  assert len(got)==len(expected)and all(expected[r[:2]]==r for r in got)
  run('./stream-radial','seven-r6-R11-0000.in','0','50000',log='fresh-eleven')
  assert Path('fresh-eleven').read_bytes()==Path('seven-R11-stream.log').read_bytes()
  run(sys.executable,'choose-image-domain.py','isotropic-r7.txt','r7','7')
  run('./eighteen-image-small-domain','r7','all-seven')
  run(sys.executable,'projective-labelled-images.py','all-seven','fresh-orbits','fresh-physical')
  assert Path('fresh-orbits').read_bytes()==Path('seven-projective-r7.json').read_bytes() and Path('fresh-physical').read_bytes()==Path('seven-physical-r7.tsv').read_bytes()
  run('./project-eight-full','unique-signed-hosts.txt','fresh-physical','contractions',log='project-log')
  run('./inside-eight-full','unique-signed-hosts.txt','contractions','pivots',log='pivot-log')
  assert not Path('pivots').read_bytes()and Path('project-log').read_bytes()==Path('project-seven-full.log').read_bytes()and Path('pivot-log').read_bytes()==Path('inside-seven-projected.log').read_bytes()
  print('PASS cold enumeration of both independent source categories and all contractions.')
if __name__=='__main__':main()

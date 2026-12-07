"""Independently regenerate paired-ray obligations and replay 45 labelled sections."""
from pathlib import Path
import json,os,runpy,shutil,subprocess,sys,tempfile
ROOT=Path(__file__).resolve().parent
def run(*args,data=None):
 return subprocess.run(args,check=True,input=data,capture_output=True).stdout
def main():
 with tempfile.TemporaryDirectory()as tmp:
  os.chdir(tmp)
  for name in ['inside-pivot-axes.py','first-exterior-input.py','pattern-input.py','quotient-sections.py','fifteen-arrays.json','four-max-orbits.json']:
   shutil.copyfile(ROOT/name,name)
  shutil.copyfile(ROOT/'checked-first-45-sections.tsv','outside-low.tsv')
  run(sys.executable,'quotient-sections.py')
  orbs=json.loads(Path('section-orbits.json').read_text())
  assert orbs==json.loads((ROOT/'section-orbits-initial.json').read_text())
  assert sum(map(len,orbs))==45 and [v[0]for v in orbs]==[0,1,2]
  for name in ['affine-strong','affine-union']:
   run('c++','-O3','-std=c++17',str(ROOT/(name+'.cpp')),'-o',name)
  for idx,expected in enumerate([1,96,14]):
   run(sys.executable,'first-exterior-input.py',str(idx))
   case=Path('exterior-section-'+str(idx)+'.json')
   assert json.loads(case.read_text())==json.loads((ROOT/case).read_text())
   assert len(json.loads(case.read_text())['patterns'])==expected
   if idx in (0,1):
    n=1 if idx==0 else 6;direct=Path('exterior-section-'+str(idx)+'.tsv').read_bytes().splitlines(keepends=True)[:n]
    output=run('./affine-strong',data=b''.join(direct))
    name='exterior-strong-'+str(idx)+'.log';assert output==(ROOT/name).read_bytes();Path(name).write_bytes(output)
   if idx in (1,2):
    data=run(sys.executable,'pattern-input.py',str(idx));out=run('./affine-union',data=data)
    assert out==(ROOT/('union-'+str(idx)+'.log')).read_bytes()
  print('PASS all 45 labelled sections: 3 projective orbits; 1, 96 and 14 highly constrained omission patterns; no exterior completion.')
if __name__=='__main__':main()

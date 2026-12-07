"""Reproduce the five terminal product classifications and their actual lattice bounds.
The analytic estimates and earlier local-field proofs have separate full
reproduction instructions. Python >=3.12; standard library only for this run.
"""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tarfile,tempfile
ROOT=Path(__file__).resolve().parent
def sha(b):return hashlib.sha256(b).hexdigest()
def run(cwd,args,expected):
 r=subprocess.run([sys.executable,*map(str,args)],cwd=cwd,capture_output=True,check=True,
                  env=dict(os.environ,PYTHONINTMAXSTRDIGITS='0'))
 assert not r.stderr and r.stdout==expected.read_bytes(),str(expected)
with tempfile.TemporaryDirectory() as d:
 base=Path(d)
 entries=json.loads((ROOT/'archives.json').read_text())
 for row in entries:
  p=ROOT/'archives'/row['file'];assert sha(p.read_bytes())==row['sha256']
  if row.get('terminal'):
   with tarfile.open(p) as f:
    assert all(m.isfile() and not Path(m.name).is_absolute() and '..' not in Path(m.name).parts for m in f)
    f.extractall(base,filter='data')
 l=base/'search2/ratio2-arch-lll';run(l,['chain.py'],l/'chain.json')
 l=base/'search2/ratio32-arch';run(l,['replay.py'],l/'replay.json')
 l=base/'search2/ratio4-6-12-arch';pd=base/'c/remaining-real-periods'
 for k,rank,digits,bound,hi in [(4,5,18000,2600,48000),(6,6,23000,3200,60000)]:
  path=l/f'r{k}'
  for name,precision,b,scale in [('large',digits,bound,hi),('small',512,10,208)]:
   run(l,['lattice.py',pd/f'r{k}/periods{precision}.json','--ratio',k,'--bits',scale,'--bound-digits',b,'--transform',path/(name+'_transform.json')],path/(name+'.json'))
 path=l/'r12'
 for name,precision,b,scale,trans in [('large',23000,3200,60000,'large_transform.json'),('medium',512,41,720,'index31-medium-transform.json')]:
  run(l,['variable_stage.py',pd/f'r12/periods{precision}.json','--bits',scale,'--coefficient-digits',b,'--index-digits',31,'--transform',path/trans],path/f'index31-{name}.json')
 ar=base/'root/arch-height'
 for v,u,cap,output in [(1,2,47,'farey-two.json'),(2,3,11,'farey-three-halves-11.json'),(1,4,28,'farey-4-28.json'),(1,6,28,'farey-6-28.json'),(1,12,105,'farey-12-105.json')]:
  run(ar,['farey.py',v,u,cap],ar/output)
  j=json.loads((ar/output).read_text()); print(f'{u}/{v}: {j["primitive_directions_tested"]} directions; centers {j["positive_center_solutions"]}')
  assert all(y-x<5 for x,y in j['positive_center_solutions'])
 print('Verified both lattice stages for five product ratios and all finite terminal lists.')

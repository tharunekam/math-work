"""Replay the retained native integer graph against a fully extracted order-51 workspace."""
import argparse,gzip,hashlib,json,shutil,subprocess
from pathlib import Path
p=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('work',type=Path)
ap.add_argument('energy',type=int,choices=[40,50,54,56])
ap.add_argument('selections',type=Path,help='order53-selections.json or the matching prior-selections.json')
ap.add_argument('--rules54',type=Path,help='frozen finite-energy-51-second directory containing its 150 exact-54 branch laws')
a=ap.parse_args();w=a.work.resolve();L=a.energy;sd=w/'saved';sd.mkdir(exist_ok=True)
def run(cmd):return subprocess.run(cmd,cwd=w,check=True)
r=next(r for r in json.loads((p/'native-checks.json').read_bytes())['rows'] if r['L']==L)
tag='edge-dual' if L>=54 else 'node-dual'
with (sd/f'{tag}-{L}.json').open('wb') as f:
 subprocess.run(['node',str(p/'replay.js'),'threshold' if L==56 else 'prior',str(L)],cwd=w,stdout=f,check=True)
run(['node',str(p/'rebuild-feature-planes.js'),str(w),str(L),tag,str(a.selections.resolve())])
if L==56:
 if (p/'interval-rules.json').is_file():rows=json.loads((p/'interval-rules.json').read_bytes())
 else:rows=[json.loads(subprocess.check_output(['node','--max-old-space-size=128',str(p/'derive-union.js'),str(i)],cwd=w)) for i in range(134)]
 assert len(rows)==134
 for v in rows:
  assert v['strict']==(256*51*51*v['lower']>10**9*L)
 (sd/'branch-forms-56-union.json').write_text(json.dumps(rows))
 run(['python3','build-rules.py',str(L)])
elif L==54:
 assert a.rules54 is not None
 for f in a.rules54.glob('branch-forms-54-part-*.json'):shutil.copyfile(f,sd/f.name)
 run(['python3','build-rules.py',str(L)])
else:(sd/f'rules-{L}.txt').write_text('0\n')
for src in ['conditional-edge','conditional-past','fixed-law51']:
 run(['g++','-std=c++17','-O3',src+'.cpp','-o',src])
run(['python3','run-conditional.py',str(L),tag,str(r.get('seen',0)+1),str(r.get('visited',12)+1)])
run(['python3','check-conditional.py',str(L),tag,'12'])
verified=json.loads((sd/f'fixed-conditional-{tag}-{L}.json').read_bytes())
assert verified['unproved']==0 and verified['seen']==r.get('seen',0)
if L!=40:
 assert int(verified['enumeration'][1])==r['visited']
 assert verified['positiveLogFloor']==r['minimumOfTestedTimes1e7']
 dig=hashlib.sha256()
 with gzip.open(sd/f'conditional-{tag}-{L}.out.gz','rb') as leaves:
  for line in leaves:dig.update(line)
 if r.get('uncompressedSha256'):assert dig.hexdigest()==r['uncompressedSha256']
 print('graph',L,verified['seen'],dig.hexdigest())

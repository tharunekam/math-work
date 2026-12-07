"""Stage the first concrete inference bands next to their semantic graph interface."""
import base64,hashlib,io,json,shutil,sys,zipfile
from pathlib import Path
from emit_lean import generate

here=Path(__file__).resolve().parent
worker=here.parents[1]
stage=Path(sys.argv[1]).resolve()
target=stage/'local-balls'
target.mkdir(parents=True,exist_ok=True)
direct=['UnitResolution','BallModel','BallRows','BallLabels']
expected={'UnitResolution':['W402.UnitResolution.inference_sound','W402.UnitResolution.database_sound'],
 'BallModel':['W402.BallModel.rule_sound'],
 'BallRows':['W402.BallRows.row_stem','W402.BallRows.touching_front','W402.BallRows.outside_front','W402.BallRows.neighbors_present'],
 'BallLabels':['W402.BallLabels.pair_identity','W402.BallLabels.read_internal','W402.BallLabels.Table.to_model']}
for name in direct:shutil.copyfile(here/(name+'.lean'),target/(name+'.lean'))
archive=base64.b64decode((here/'ball-unsat.zip.b64').read_bytes())
assert hashlib.sha256(archive).hexdigest()=='01f2bb3b5cc4a01ca2615e3b98df71d7a2a84d3d5a874152f46facc9239e5bb3'
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 assert z.testzip() is None
 for tag,name,index in [('open','Open',8),('triangle','Triangle',9)]:
  core=json.loads(z.read(tag+'-core.json'))
  generate(core,target,name)
  assert index*32>=len(core['rules'])
  direct.extend([name+'BallData',name+'Ball'+f'{index:02}'])
manifest={}
for name in direct:
 data=(target/(name+'.lean')).read_bytes()
 manifest[name]={'path':'local-balls/'+name+'.lean','source_bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
  'imports':[line.split()[1] for line in data.decode().splitlines() if line.startswith('import ')],
  'exports':expected.get(name,[])}
(target/'kernel-inputs.json').write_text(json.dumps(manifest,indent=2)+'\n')
shutil.copyfile(worker/'local-balls/verify_modules.py',target/'verify_modules.py')

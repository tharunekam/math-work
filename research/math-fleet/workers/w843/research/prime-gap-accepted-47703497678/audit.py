from datetime import datetime,timezone
from hashlib import sha256,sha1
from pathlib import Path
from zipfile import ZipFile
import json,subprocess,sys
base=Path(__file__).resolve().parent
# All sources are read from immutable worker Git objects and independently compared to the two original clean checker receipts.
repo=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else base.parent/'worker.git'
worker='97f88c6bccf837af8fbd98526037961f49e1f9da'
prefix='research/math-fleet/workers/w843/research/'
sources={'H2':'prime-gap-versioned/H2.lean','H3':'prime-gap-versioned/H3.lean','H1':'prime-gap-packet/H1.lean','Reduction':'prime-gap-packet/Reduction.lean'}
def git(*args):return subprocess.check_output(['git','-C',str(repo),*args])
paths=git('ls-tree','-r',worker,prefix).decode().splitlines()
found=[line.split('\t',1)[1][len(prefix):] for line in paths if 'blob c038587dfb2023183f867fa3a70f167bbc5c7d5d\t' in line]
assert found, 'missing immutable clean H4 source'
sources['H4']=found[0]

rows={}
objects={'Reduction':'6ccecd1c61a7917f93f97794e4f4a866e74cff6b','H1':'2b3d27ee11a84e0cf521d46402656a9ea2aa49ab','H2':'1bb7c35b24f8b33619f27caaef8d469a4e5661e8','H3':'18f6f2908743f22e61536570246d8aef8983e88d','H4':'c038587dfb2023183f867fa3a70f167bbc5c7d5d'}
for n,job,artifact,digest in [('H2',146252626730,16017052441,'03429198759223fefe4445f58c542839246a0e52e7edf9b650140773229f323b'),('H3',146252626482,16016563378,'475b4a51a95b63c0d8eaf353df1372ca290766a3e83a33008dcb046ee65e5e46')]:
 p=base/(str(artifact)+'.zip');assert sha256(p.read_bytes()).hexdigest()==digest
 with ZipFile(p) as z:
  assert z.testzip() is None;tree=json.loads(z.read('clean-tree.json'));version=z.read('lean-version.txt').decode().strip();verdict=json.loads(z.read('verdict.json'));arg=z.read('command.txt').decode().strip();status=z.read('checker.exit').decode().strip()
  assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
  assert tree['base']=='3b0df696819a2563396695498eaffb48d53151aa' and tree['commit']=='22618eecd0eb843ef80474939b512c8e5ff26c54' and tree['tree']=='fb89ab786805f2ffa10b5bdb8e50fb96dbb04590'
  for member,value in tree['files'].items():
   assert value['git_blob']==objects[member] and value['lint']['ok'] is True and not value['lint']['errors']
   source=git('show',worker+':'+prefix+sources[member])
   assert sha256(source).hexdigest()==value['sha256'] and sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()==objects[member]
  path=tree['files'][n]['path'];assert arg=='bash /repo/tools/check.sh '+path+' /out/verdict.json' and status=='0'
  assert verdict['file']==path and verdict['verdict']=='accepted' and verdict['reason']=='kernel accepted; axioms within propext, Classical.choice, Quot.sound'
  rows[n]={'job':job,'artifact':artifact,'artifact_sha256':digest,'version':version,'command':arg,'exit':0,'verdict':verdict,'checker_log':z.read('checker.log').decode(),'source_sha256':tree['files'][n]['sha256'],'source_blob':objects[n]}
rec={'run':47703497678,'base':tree['base'],'commit':tree['commit'],'tree':tree['tree'],'source_worker':worker,'source_prefix':prefix,'source_paths':sources,'all_clean_file_blobs':objects,'accepted':rows}
(base/'accepted-two.json').write_text(json.dumps(rec,indent=2,ensure_ascii=False)+'\n');print('accepted two original stock verdicts')

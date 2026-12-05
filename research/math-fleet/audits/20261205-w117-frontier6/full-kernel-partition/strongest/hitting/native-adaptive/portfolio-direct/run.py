"""Run a non-overlapping shard of guard-adaptive full original-source proofs and check all resulting tapes."""
from pathlib import Path
import sys,hashlib,gzip,json,os,subprocess,tempfile,shutil
r=Path(sys.argv[1]).resolve();shard=int(sys.argv[2]);assert 0<=shard<9
here=Path(__file__).resolve().parent;parent=here.parent;out=Path('proofs').resolve();out.mkdir();q=json.loads((here/'scope.json').read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
f=r/'input/inputs/formula.cnf';f.parent.mkdir(exist_ok=True,parents=True);p=Path('research/math-fleet/workers/w117/runs/20261205-green17-h4/residual/inputs/formula.cnf');shutil.copyfile(p,f);assert H(f.read_bytes())==q['source_sha256']
cpp=here/'hit_original.c';assert H(cpp.read_bytes())==q['source_c_sha256'];exe=out/'hit-c';subprocess.run(['cc','-O2','-mpopcnt','-std=c11',str(cpp),'-o',str(exe)],check=True);env=dict(os.environ,W117_ADAPTIVE_NATIVE=str(exe))
roster=parent.parent/'regional-first-four/canonical-roster.json';assert H(roster.read_bytes())=='31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612';guards=json.loads(roster.read_bytes());rows=q['direct_targets'][shard::9];assert len(rows)==17
records=[]
for item in rows:
 i=item['id'];assert i not in q['already_local_first20'] and item['guard']==guards[i]
 with tempfile.TemporaryDirectory()as td:
  tmp=Path(td);req=tmp/'request.json';req.write_text(json.dumps(item));subprocess.run([sys.executable,str(parent/'wide_branch.py'),str(req),'105',str(out),'9000000'],env=env,check=True)
  rec=json.loads((out/f'{i}.json').read_bytes());assert rec['guard']==guards[i];s=dict(id=i,exit=rec['exit'],words=0)
  if rec['exit']==20:
   raw=gzip.decompress((out/f'{i}.u16.gz').read_bytes());cert=tmp/f'{i}.u16';cert.write_bytes(raw);assert H(raw)==rec['raw_sha256'];obs=json.loads(subprocess.check_output(['node',str(parent.parent/'regional-first-four/check.cjs'),str(f),str(roster),str(i),str(cert)],text=True));assert obs['nodes']==rec['replay']['nodes'] and obs['conflicts']==rec['replay']['true_conflicts'] and obs['branch']==rec['replay']['multiway_resolutions'] and obs['forced']==rec['replay']['single_red_inferences']
   s.update(words=obs['nodes'],sha256=H(raw),js_replay=obs)
  records.append(s)
  (out/'targets.json').write_text(json.dumps(dict(head=os.environ['GITHUB_SHA'],shard=shard,source_sha256=q['source_sha256'],scope_sha256=H((here/'scope.json').read_bytes()),records=records),indent=2)+'\n')
print('SOURCE_CHECKED',[(i['id'],i['words'])for i in records if i['exit']==20],flush=True)

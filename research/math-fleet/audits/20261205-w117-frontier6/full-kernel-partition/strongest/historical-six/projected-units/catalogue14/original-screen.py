"""Independently recover the fourteen exact historical catalogue exclusions from original rows alone."""
from pathlib import Path
import hashlib,gzip,json,tempfile,subprocess,time
D=Path(__file__).resolve().parent
R=D.parents[4]
CNF=R/'input/inputs/formula.cnf'
sha=lambda b:hashlib.sha256(b).hexdigest()
doc=json.loads((D.parent/'catalogue-positive-chains.json').read_bytes())
assert sha(CNF.read_bytes())==doc['formula'] and len(doc['unique_catalogue_support'])==14
control_root=D.parent.parent/'new-canonical-1998';sample=json.loads((control_root/'direct-original.json').read_bytes())
with tempfile.TemporaryDirectory(dir='/dev/shm') as td:
 t=Path(td)/'binary';t.write_bytes(gzip.decompress((control_root/'source-1998.ptree.gz').read_bytes()))
 verify=R/'checked_tree';solver=R/'original_tree'
 assert json.loads(subprocess.check_output([str(verify),str(CNF),str(t),*map(str,sample['guard'])],text=True))==sample['audit']
 for item in sorted(doc['unique_catalogue_support'],key=lambda d:-len(d['row'])):
  cid=item['id'];g=[-x for x in item['row']];assert all(v>0 for v in g)
  prior=D/(str(cid)+'.json')
  if prior.is_file() and json.loads(prior.read_bytes()).get('verified'):continue
  started=time.monotonic();q=subprocess.run([str(solver),str(CNF),str(t),'120000',*map(str,g)],capture_output=True,text=True)
  sr=dict(catalogue_id=cid,clause=item['row'],guard=g,source_formula_sha256=sha(CNF.read_bytes()),visited_limit=120000,exit=q.returncode,stdout=q.stdout,stderr=q.stderr,search_seconds=round(time.monotonic()-started,3),verified=False)
  if q.returncode==0 and json.loads(q.stdout)['complete']:
   raw=t.read_bytes();audit=json.loads(subprocess.check_output([str(verify),str(CNF),str(t),*map(str,g)],text=True));assert audit['verified'];b=gzip.compress(raw,6,mtime=0);(D/(str(cid)+'.ptree.gz')).write_bytes(b);sr.update(verified=True,replay=audit,raw_sha256=sha(raw),compressed_sha256=sha(b),bytes=len(b))
  prior.write_text(json.dumps(sr,indent=2)+'\n');print(cid,sr['verified'],sr.get('replay',{}).get('unit_conflicts'),sr['search_seconds'],flush=True)

"""Independently certify or retain each canonical survivor of one restored orbit."""
from pathlib import Path
from hashlib import sha256
import argparse,sys,json,subprocess,tempfile,runpy
P=argparse.ArgumentParser(description=__doc__)
for k in ('canonical','geometry','scope','input','census','output'):P.add_argument('--'+k,type=Path,required=True)
P.add_argument('--extra-slices',nargs='*',type=Path,default=[])
a=P.parse_args()
sys.path.insert(0,str(a.geometry.resolve()));sys.path.insert(0,str(a.scope.resolve()))
import extend as E
from verify_wide import source_table,replay
from advance import direct_table
def read(p):return json.loads(p.read_bytes())
def digest(x):return sha256(E.canonical(x)).hexdigest()
def need(b,m):
 if not b:raise ValueError(m)
seed=read(a.input);fixed=seed['hosts'];raw=read(a.census);children=E.audit(raw,fixed);node=E.ident(fixed)
need(E.ident(fixed[:2])=='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7','Wrong root')
candidates=[i for i,w in enumerate(raw['witnesses'],1)if w[5]==0];need(len(candidates)==len(children),'Bad survivor list')
base=a.scope/'template-bank';bank={k:v['certificate']for k,v in read(base/'minimized-deeper-bank.json')['proof_bank'].items()}
for c in read(base/'three-certificate-bank.json')['proof_bank']:
 x=c['proof'];bank[digest(x)]=x
for folder in a.extra_slices:
 for path in folder.glob('cases-*.json'):
  r=read(path)
  for k,x in r.get('geometry_certificates',{}).items():
   need(digest(x)==k,'Wrong optional template SHA');bank[k]=x
driver=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'));model=driver['make_base'](323);D=source_table(a.canonical,323)
for h in fixed:D=direct_table(D,model['long_orbit_seeds'][h['orbit']],h)
def certify(T,tmp):
 for k,c in bank.items():
  try:kind=replay(T,c)
  except ValueError:continue
  return {'status':'EXCLUDED','obstruction':kind,'certificate':c,'transferred_certificate_sha256':k}
 path=tmp/'D.json';path.write_bytes(E.canonical({'sample':323,'defects':sorted(T.items())}))
 try:
  run=subprocess.run(['node','--max-old-space-size=320',str(a.geometry/'discover.mjs'),str(a.geometry/'wide.mjs'),str(path)],capture_output=True,check=True,timeout=110)
  c=json.loads(run.stdout)
 except subprocess.TimeoutExpired:return {'status':'UNRESOLVED','reason':'110-second bounded geometry'}
 except subprocess.CalledProcessError as e:
  if e.returncode not in (-9,-6,134,137):raise
  return {'status':'UNRESOLVED','reason':'bounded geometry memory limit'}
 if 'terminal' in c:return {'status':'EXCLUDED','obstruction':replay(T,c),'certificate':c}
 return {'status':'UNRESOLVED','geometry':c}
records=[]
with tempfile.TemporaryDirectory(dir=a.output.parent)as td:
 for i,c,entry in zip(candidates,children,raw['survivors']):
  table=direct_table(D,model['long_orbit_seeds'][c['orbit']],c);verdict=certify(table,Path(td))
  rec={'case':i,'host':c,'node':E.ident(fixed+[c]),'independent_local_replay':entry['independent_local_replay'],'global_necessary_checks':entry['global_necessary_checks'],'geometry':verdict}
  records.append(rec);print('Certified child',i,verdict['status'],verdict.get('obstruction','open'),flush=True)
open_count=sum(v['geometry']['status']!='EXCLUDED' for v in records)
receipt={'sample':323,'first_host_case':3,'second_host_case':1392,'third_host_case':seed['third_host_case'],'fixed_hosts':fixed,'fixed_prefix':node,'fourth_orbit':raw['selected_orbit_zero_based'],'signed_placements':len(raw['witnesses']),'canonical_outcomes':raw['outcomes'],'canonical_source_commit':E.SOURCE,'geometry_commit':'43632892ae860022331c6357198d9d4972ce89c4','cross_sample_clauses_commit':'e0205d63d6b81813645f4f2a1efb661d6d45bb11','canonical_census_sha256':sha256(a.census.read_bytes()).hexdigest(),'canonical_positives':candidates,'tested_fourth_hosts':records,'geometric_survivors':open_count,'fourth_orbit_ownership':'RELEASED_AFTER_EXHAUSTION','fixed_third_host_excluded':open_count==0,'ambient_completion_proved':False}
with a.output.open('xb') as f:f.write(E.canonical(receipt)+b'\n')
print('Finished',seed['third_host_case'],'with',open_count,'survivors',flush=True)

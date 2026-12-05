"""Replay stored exact sparse-geometry certificates on outstanding signed third host choices."""
from pathlib import Path
from hashlib import sha256
import argparse,json,runpy,sys
ap=argparse.ArgumentParser(description=__doc__)
for k in ('canonical','geometry','slice','additional-bank','earlier-bank','out'):ap.add_argument('--'+k,required=True,type=Path)
args=ap.parse_args()
sys.path.insert(0,str(args.geometry.resolve()))
from verify_wide import source_table,replay
from advance import direct_table
def read(p):return json.loads(p.read_bytes())
def compact(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
r=read(args.slice);model=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))['make_base'](323)
D0=source_table(args.canonical,323);hosts=r['parent_hosts']
assert sha256(compact(hosts)).hexdigest()==r['parent_sha256']=='3faa163bb92e58c7d12bde071a6a0d5ebf00ac8941bb76550707fe795fe0a9e7'
for h in hosts:D0=direct_table(D0,model['long_orbit_seeds'][h['orbit']],h)
proofs={k:c['certificate']for k,c in read(args.additional_bank)['proof_bank'].items()}
for q in read(args.earlier_bank)['proof_bank']:
 c=q['proof'];proofs[sha256(compact(c)).hexdigest()]=c
for row in r['rows']:
 if row['classification']not in ('SURVIVES_BOUNDED_SCREENS','DEFERRED_GEOMETRY'):continue
 case=row['case'];h=row['host'];D=direct_table(D0,model['long_orbit_seeds'][h['orbit']],h);pts=hosts+[h]
 for digest,proof in proofs.items():
  try:kind=replay(D,proof)
  except ValueError:continue
  out={'sample':323,'first_host_case':3,'second_host_case':1392,'third_host_case':case,'fixed_hosts':pts,'fixed_prefix':sha256(compact(pts)).hexdigest(),'parent_slice_sha256':sha256(args.slice.read_bytes()).hexdigest(),'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce','geometry_commit':'43632892ae860022331c6357198d9d4972ce89c4','sparse_certificate_bank_commit':'e0205d63d6b81813645f4f2a1efb661d6d45bb11','parent_geometry':{'status':'EXCLUDED','obstruction':kind,'certificate':proof,'transfer_sha256':digest},'fixed_third_host_excluded':True,'geometric_survivors':0,'fourth_orbit_ownership':'RELEASED_BY_PARENT_OBSTRUCTION','ambient_completion_proved':False}
  args.out.mkdir(parents=True,exist_ok=True);f=args.out/f'case-{case:05d}.json';data=compact(out)+b'\n'
  if f.exists():assert f.read_bytes()==data
  else:f.write_bytes(data)
  print('EXCLUDED',case,kind,flush=True);break
 else:print('REQUIRES FOURTH ORBIT',case,flush=True)

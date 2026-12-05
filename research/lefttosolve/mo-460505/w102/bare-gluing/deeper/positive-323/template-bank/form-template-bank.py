"""Replay three exact plane certificates on the 3,420 second hosts of sample 323 case 3."""
import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import runpy
import sys
from functools import lru_cache

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--canonical',type=Path,required=True)
p.add_argument('--deeper',type=Path,required=True)
p.add_argument('--root',type=Path,required=True)
p.add_argument('--certificates',type=Path,nargs='+',required=True)
p.add_argument('--output',type=Path,required=True)
args=p.parse_args()
sys.path.insert(0,str(args.deeper.resolve()))
import verify_wide
import advance
driver=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))
def canonical(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def digest(x):return sha256(canonical(x)).hexdigest()
# Pure memoization of the independently written vector arithmetic, without changing its operations.
verify_wide.add=lru_cache(maxsize=300000)(verify_wide.add)
verify_wide.sub=lru_cache(maxsize=300000)(verify_wide.sub)
verify_wide.neg=lru_cache(maxsize=2187)(verify_wide.neg)
root=json.loads(args.root.read_bytes())['hosts']
if len(root)!=1 or digest(root)!='07048e43ea1659e0269376db949de292e84f792921948100b4388777746eb960':raise ValueError('Incorrect root')
model=driver['make_base'](323);ori=verify_wide.source_table(args.canonical,323)
D0=advance.direct_table(ori,model['long_orbit_seeds'][9],root[0])
import tempfile
with tempfile.TemporaryDirectory() as td:
 f=Path(td)/'base.json';f.write_bytes(canonical(model))
 tools,choices=driver['options_after'](f,root)
orbit=min(choices,key=lambda j:(len(choices[j]),j))
if orbit!=13 or len(choices[orbit])!=855:raise ValueError('Unexpected unsigned choices')
bank=[]
for path in args.certificates:
 raw=path.read_bytes();ref=json.loads(raw)
 if ref['input_hosts'][:1]!=root or ref['status']!='EXCLUDED':raise ValueError('Wrong exemplar')
 bank.append({'source_receipt_sha256':sha256(raw).hexdigest(),'exemplar':ref['input_hosts'][1],'sample':323,
              'proof':ref['certificate'],'status':ref['obstruction']})
rows=[];counts=[0]*len(bank)
for j,(_,_,_,v,a) in enumerate(sorted(choices[orbit],key=lambda e:(e[3],e[4]))):
 for sa,sv in product((0,1),repeat=2):
  case=4*j+2*sa+sv+1
  host={'orbit':orbit,'vertex_a':list(tools['PG'][a]),'vertex_v':list(tools['PG'][v]),'signs':[sa,sv]}
  D=advance.direct_table(D0,model['long_orbit_seeds'][orbit],host)
  for k,entry in enumerate(bank):
   try:status=verify_wide.replay(D,entry['proof'])
   except ValueError:continue
   if status!=entry['status']:raise ValueError('Inconsistent replay')
   counts[k]+=1;rows.append([case,k]);break
 if j%150==149:print('Verified',4*(j+1),'cases;',len(rows),'certified exclusions',flush=True)
out={'sample':323,'first_host_case':3,'first_host_prefix_sha256':digest(root),'case_ids_one_based':True,
     'canonical_second_orbit':orbit,'signed_cases':3420,'catalogue_sha256':digest(model['catalogue']),
     'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce',
     'replay_source_commit':'43632892ae860022331c6357198d9d4972ce89c4',
     'case_order':'lexicographic by (PG index of v, PG index of a, sign a, sign v)',
     'matched_rows':[{'case_id':i,'certificate_zero_based':k} for i,k in rows],
     'proof_bank':bank,'exclusions':len(rows),'unresolved_under_templates':3420-len(rows),
     'counts_by_first_matching_certificate':counts,'ambient_completion_proved':False}
args.output.write_bytes(canonical(out)+b'\n')
print('Complete 3420 cases',counts,len(rows),flush=True)

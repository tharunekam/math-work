"""Extract small forbidden signed-defect conjunctions relative to bare Bose data."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
import runpy
import sys
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--canonical',required=True,type=Path);p.add_argument('--deeper',type=Path,required=True)
p.add_argument('--bank',type=Path,required=True);p.add_argument('--root',type=Path,required=True)
p.add_argument('--output',type=Path,required=True)
a=p.parse_args()
sys.path.insert(0,str(a.deeper.resolve()))
import verify_wide as v
from advance import direct_table
v.add=lru_cache(maxsize=300000)(v.add);v.sub=lru_cache(maxsize=300000)(v.sub);v.neg=lru_cache(maxsize=2187)(v.neg)
data=json.loads(a.bank.read_bytes());fixed=json.loads(a.root.read_bytes())['hosts'][0]
model=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'))['make_base'](323)
bare=v.source_table(a.canonical,323);first=direct_table(bare,model['long_orbit_seeds'][fixed['orbit']],fixed)
clauses=[]
for idx,entry in enumerate(data['proof_bank']):
 ref=entry['exemplar'];D=direct_table(first,model['long_orbit_seeds'][ref['orbit']],ref)
 available=tuple(sorted((d,t) for d,t in D.items() if d<v.neg(d) and d not in bare))
 def holds(assumptions):
  M=dict(bare)
  for d,t in assumptions:M[d]=M[v.neg(d)]=t
  try:return v.replay(M,entry['proof'])==entry['status']
  except ValueError:return False
 orders=[list(available),list(reversed(available))]
 rng=random.Random(323*100+idx)
 for _ in range(18):
  order=list(available);rng.shuffle(order);orders.append(order)
 found=set()
 for order in orders:
  S=set(available);assert holds(S) and not holds(())
  for d in order:
   if holds(S-{d}):S.remove(d)
  # Removing an item may allow a subsequently different truncated closure order.
  changed=True
  while changed:
   changed=False
   for d in sorted(S):
    if holds(S-{d}):S.remove(d);changed=True
  assert holds(S) and all(not holds(S-{d}) for d in S)
  found.add(tuple(sorted(S)))
 for s in sorted(found,key=lambda x:(len(x),x)):
  cols=sum(d in first for d,t in s)
  clauses.append({'certificate_zero_based':idx,'required_extra_projective_defects':s,'count':len(s),
                  'directions_supplied_by_first_host':cols,'directions_supplied_by_second_host':len(s)-cols,
                  'irreducible_for_given_replay_under_single_deletion':True})
 print('template',idx,'row sizes',[(c['count'],c['directions_supplied_by_first_host'],c['directions_supplied_by_second_host']) for c in clauses if c['certificate_zero_based']==idx],flush=True)
receipt={'sample':323,'bare_sample_sha256':data['catalogue_sha256'],'canonical_source_commit':data['canonical_source_commit'],'verifier_commit':data['replay_source_commit'],'template_bank_sha256':sha256(a.bank.read_bytes()).hexdigest(),'baseline':'Only the 218 mandatory signed defects of the bare sample 323. Each listed projective difference d enforces the specified sum at d and -d.','logical_consequence':'Any extension of this bare sample containing all the extra signed-defect assignments of at least one listed clause is impossible. The same certificate is replayed using only that sparse assignment.','clause_count':len(clauses),'clauses':clauses,'ambient_completion_proved':False}
a.output.write_text(json.dumps(receipt,sort_keys=True,separators=(',',':'))+'\n')

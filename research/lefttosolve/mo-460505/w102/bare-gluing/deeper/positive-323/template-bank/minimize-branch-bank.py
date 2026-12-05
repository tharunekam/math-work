"""Derive sparse sufficient obstructions over the bare sample from deeper certified branches."""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import argparse,json,random,runpy,sys
p=argparse.ArgumentParser(description=__doc__)
for k in ('canonical','geometry','three','first-fourth','other-fourth','deferred-fourth','output'):p.add_argument('--'+k,required=True,type=Path)
args=p.parse_args()
sys.path.insert(0,str(args.geometry.resolve()))
import verify_wide as V
from advance import direct_table
V.add=lru_cache(maxsize=220000)(V.add);V.sub=lru_cache(maxsize=220000)(V.sub);V.neg=lru_cache(maxsize=2187)(V.neg)
drv=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'));model=drv['make_base'](323);bare=V.source_table(args.canonical,323)
def raw(p):return json.loads(p.read_bytes())
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
tests=[];seen=set()
def add(h,cert,origin):
 key=sha256(canon(cert)).hexdigest()
 signature=(key,sha256(canon(h)).hexdigest())
 if signature in seen:return
 seen.add(signature);tests.append((h,cert,origin,key))
for n,c in raw(args.three)['conditional_exclusions'].items():add(c['input_hosts'],c['certificate'],c['signed_case_one_based'])
for n,c in raw(args.first_fourth)['conditional_exclusions'].items():add(c['input_hosts'],c['certificate'],f'1177/{n}')
for f in (args.other_fourth,args.deferred_fourth):
 d=raw(f);add(d['fixed_hosts']+[d['fourth_host']],d['geometry_result']['certificate'],f"{d['third_host_case']}/{d['only_globally_viable_fourth_case']}")
bank={};clauses={}
for index,(hosts,cert,origin,ck) in enumerate(tests):
 D=bare
 for h in hosts:D=direct_table(D,model['long_orbit_seeds'][h['orbit']],h)
 original_kind=V.replay(D,cert)
 orig=sorted((d,t)for d,t in D.items() if d<V.neg(d) and d not in bare)
 @lru_cache(maxsize=None)
 def holds(values):
  x=dict(bare)
  for dust,val in values:x[dust]=x[V.neg(dust)]=val
  try:return V.replay(x,cert)==original_kind
  except ValueError:return False
 rng=random.Random(32300+index);orders=[orig,list(reversed(orig))]
 for _ in range(5):
  qq=list(orig);rng.shuffle(qq);orders.append(qq)
 candidates=set()
 for order in orders:
  s=set(orig)
  if holds(()):s.clear()
  else:
   while True:
    changed=False
    for q in order:
     if q in s and holds(tuple(sorted(s-{q}))):s.remove(q);changed=True
    if not changed:break
  t=tuple(sorted(s));assert holds(t)and all(not holds(tuple(sorted(s-{q})))for q in s);candidates.add(t)
 bank.setdefault(ck,{'original_kind':original_kind,'certificate':cert,'sources':[]})['sources'].append({'third_or_third_fourth_signed_indices':origin,'full_exemplar_hosts':hosts})
 for t in candidates:clauses.setdefault(t,set()).add(ck)
 print('minimized',index+1,'of',len(tests),'extra assumptions',sorted(map(len,candidates)),flush=True)
out={'sample':323,'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce','verification_source_commit':'43632892ae860022331c6357198d9d4972ce89c4','base_signed_directions':len(bare),'base_catalogue_sha256':sha256(canon(model['catalogue'])).hexdigest(),'clause_meaning':'Any completion of the bare sample containing all these assignments at both signs of each projective difference is impossible.','proof_bank':bank,'forbidden_conjunctions':[{'required_extra_projective_defects':k,'count':len(k),'proof_sha256':sorted(ids)}for k,ids in sorted(clauses.items(),key=lambda x:(len(x[0]),x[0]))],'ambient_completion_proved':False}
args.output.write_bytes(canon(out)+b'\n')
print('Unique proofs',len(bank),'unique clauses',len(clauses),'sizes',sorted(len(c)for c in clauses),flush=True)

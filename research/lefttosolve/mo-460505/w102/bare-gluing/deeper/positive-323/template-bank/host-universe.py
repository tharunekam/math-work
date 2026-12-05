"""Transfer sparse sample-323 impossibility clauses to every native Bose-host orbit."""
import argparse
from collections import Counter,defaultdict
from hashlib import sha256
from functools import lru_cache
from itertools import combinations,product
import json
from pathlib import Path
import runpy,tempfile

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--canonical',required=True,type=Path);p.add_argument('--clauses',required=True,type=Path)
p.add_argument('--output',type=Path,required=True);p.add_argument('--additional-bank',type=Path);args=p.parse_args()
sparse=json.loads(args.clauses.read_bytes());assert sparse['sample']==323
original_count=len(sparse['clauses'])
if args.additional_bank:
 extra=json.loads(args.additional_bank.read_bytes());assert extra['sample']==323
 known={tuple(map(tuple,q['required_extra_projective_defects']))for q in sparse['clauses']}
 for q in extra['forbidden_conjunctions']:
  values=tuple(map(tuple,q['required_extra_projective_defects']))
  if values not in known:sparse['clauses'].append(q);known.add(values)
driver=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'))
base=driver['make_base'](323)
with tempfile.TemporaryDirectory() as td:
 p=Path(td)/'base.json';p.write_text(json.dumps(base))
 geom,options=driver['options_after'](p,[])
signed_facts=sorted({tuple(k) for q in sparse['clauses'] for k in q['required_extra_projective_defects']})
def ternary(x):return tuple((x//(3**i))%3 for i in reversed(range(7)))
def label(x):return sum(d*3**i for i,d in enumerate(reversed(x)))
fact_bits=[1<<geom['idx'](ternary(d))for d,t in signed_facts]
masks=[sum(1<<signed_facts.index(tuple(q)) for q in c['required_extra_projective_defects']) for c in sparse['clauses']]
vertical=geom['idx']((0,)*6+(1,));verticalbit=1<<vertical
pindex={};single=[];summaries={};signature_counts={};row_names={}
@lru_cache(maxsize=300000)
def hits(signature):return tuple(i for i,mask in enumerate(masks)if signature&mask==mask)
for i in sorted(options):
 groups=defaultdict(list);singles=[]
 for j,(ns,sh,fs,v,a) in enumerate(sorted(options[i],key=lambda x:(x[3],x[4]))):
  first=geom['line'](geom['holes'][i],a)&~(1<<a);second=geom['line'](a,v)&~(1<<v)
  cross=0
  for x in geom['names'](sh&~verticalbit):cross|=geom['restline'](vertical,x)
  oriented_a=[label(geom['PG'][a]),label(geom['neg'](geom['PG'][a]))]
  oriented_v=[label(geom['PG'][v]),label(geom['neg'](geom['PG'][v]))]
  flags=defaultdict(list)
  for sa,sv in product(range(2),repeat=2):
   sign=0
   for f,((_,t),b) in enumerate(zip(signed_facts,fact_bits)):
    val=(0 if b&sh else oriented_a[sa] if b&first else oriented_v[sv] if b&second else -1)
    if val==t:sign|=1<<f
   case=4*j+2*sa+sv+1
   flags[sign].append(case)
   if hits(sign):singles.append([case,hits(sign)])
  for sign,ids in flags.items():groups[sign].append((ns,sh,fs,cross,ids))
 pindex[i]=groups;single.extend([i,c,list(h)]for c,h in singles)
 signature_counts[i]={s:sum(len(v[4]) for v in entries)for s,entries in groups.items()}
 summaries[i]={'signed_placements':4*len(options[i]),'native_single_host_exclusions':len(singles)}
pairs=Counter();cross_rows=[];examples={}
for i,j in combinations(sorted(options),2):
 cart=0;compatible=0;novel=0;new_over_old=0;by_clause=Counter()
 for s,aa in pindex[i].items():
  for t,bb in pindex[j].items():
   which=hits(s|t)
   if not which:continue
   cart+=signature_counts[i][s]*signature_counts[j][t]
   individual=bool(hits(s) or hits(t))
   for ns,sh,fs,cross,ids in aa:
    for ns2,sh2,fs2,_,ids2 in bb:
     if ns2&(ns|sh) or sh2&(ns|fs|cross) or fs2&sh:continue
     count=len(ids)*len(ids2);compatible+=count
     if not individual:novel+=count
     if not any(k<original_count for k in which):new_over_old+=count
     for k in which:
      by_clause[k]+=count;examples.setdefault(k,[i,ids[0],j,ids2[0]])
 if cart:
  row={'orbits':[i,j],'cartesian_matching_pairs':cart,'structurally_compatible_matching_pairs':compatible,'requires_joint_host_assignments':novel,'matches_by_clause':dict(sorted(by_clause.items()))}
  cross_rows.append(row)
  pairs.update(cart=cart,compatible=compatible,joint=novel,new_over_old=new_over_old)
print('signed universe',sum(x['signed_placements']for x in summaries.values()),'single',len(single),'matching pairs',dict(pairs),'orbit pairs',len(cross_rows),flush=True)
out={'sample':323,'canonical_source_commit':'b64214ec2bc8459016e98b38bdd3a4be5cb333ce','clause_commit':'d37e24fcb14e4de9eaa25673647b37505f99e7c3','clause_receipt_sha256':sha256(args.clauses.read_bytes()).hexdigest(),'case_indices_one_based':True,'orbits_zero_based':True,'case_order':'signed PG(v), PG(a), sign_a, sign_v','projective_facts':signed_facts,'required_masks':masks,'signed_universe':sum(x['signed_placements']for x in summaries.values()),'orbits':summaries,'single_host_exclusions':single,'cartesian_pair_matches':pairs['cart'],'structurally_compatible_pair_matches':pairs['compatible'],'compatible_matches_requiring_both_hosts':pairs['joint'],'per_orbit_pair':cross_rows,'first_examples_by_clause':examples,'all_36_hosts_or_ambient_completion_proved':False}
if args.additional_bank:
 out['additional_sparse_bank_sha256']=sha256(args.additional_bank.read_bytes()).hexdigest()
 out['total_distinct_clauses']=len(sparse['clauses'])
 out['new_compatible_pair_exclusions_beyond_original_bank']=pairs['new_over_old']
 out['clause_lookup']=[q['required_extra_projective_defects']for q in sparse['clauses']]
args.output.write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')

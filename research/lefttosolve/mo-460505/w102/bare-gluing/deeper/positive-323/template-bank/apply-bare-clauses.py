"""Apply sparse sample-323 incompatibilities to exact previously enumerated signed host choices."""
import json,runpy,sys,argparse
from pathlib import Path
from itertools import product
from hashlib import sha256
parser=argparse.ArgumentParser(description=__doc__)
for key in ('canonical','deeper','clause-file','first-host-directory','output'):
 parser.add_argument('--'+key,required=True,type=Path)
args=parser.parse_args();sys.path.insert(0,str(args.deeper.resolve()))
from verify_wide import source_table,neg
from advance import direct_table
canon=runpy.run_path(str(args.canonical/'screen-one-bose-orbit.py'));model=canon['make_base'](323)
baseline=source_table(args.canonical,323);proofs=json.loads(args.clause_file.read_bytes())['clauses']
P=args.first_host_directory;fps=sorted(P.glob('cases-*.json'))
rows=[r for f in fps for r in json.loads(f.read_bytes())['rows']]
assert sorted(r['case'] for r in rows)==list(range(1,3997))
def match(D):return [i for i,q in enumerate(proofs) if all(D.get(d)==t and D.get(neg(d))==t for d,t in q['required_extra_projective_defects'])]
matches=[];trigger_by_direction={}
for r in rows:
 h=r['host'];D=direct_table(baseline,model['long_orbit_seeds'][h['orbit']],h);hits=match(D)
 if hits:matches.append([r['case'],r['status'],hits])
 for k,pr in enumerate(proofs):
  remaining=[d for d,t in pr['required_extra_projective_defects'] if D.get(d)!=t]
  if len(remaining)==1 and remaining[0] not in D:
   trigger_by_direction.setdefault((k,remaining[0]),[]).append(r['case'])
from collections import Counter
summary={'sample':323,'orbit':9,'signed_placements':len(rows),'prior_census_commit':'d080a79809e8e2a9631d576b5d7baf940b857e22','sparse_clause_commit':'d37e24fcb14e4de9eaa25673647b37505f99e7c3','complete_clause_exclusions':matches,'exclusions_by_prior_status':dict(Counter(r[1] for r in matches)),'conditional_single_direction_restrictions':[{'clause_zero_based':k,'last_projective_difference':d,'required_value_forbidden':next(v for e,v in proofs[k]['required_extra_projective_defects'] if e==d),'first_host_cases':ids}for (k,d),ids in sorted(trigger_by_direction.items())],'case_ids_one_based':True,'ambient_completion_proved':False}
args.output.write_text(json.dumps(summary,sort_keys=True,separators=(',',':'))+'\n')
print('New complete first host exclusions',summary['exclusions_by_prior_status'],'singletons',[(r['clause_zero_based'],r['last_projective_difference'],len(r['first_host_cases']))for r in summary['conditional_single_direction_restrictions']],flush=True)

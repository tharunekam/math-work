"""Replay independent canonical placement feasibility and geometry for every realized clause."""
import argparse,json,runpy,tempfile
from pathlib import Path
from types import SimpleNamespace
from hashlib import sha256
import sys
P=argparse.ArgumentParser(description=__doc__)
for n in ('canonical','geometry','universe','old-clauses','old-bank','additional-bank','output'):P.add_argument('--'+n,required=True,type=Path)
a=P.parse_args();sys.path.insert(0,str(a.geometry.resolve()))
from verify_wide import source_table,replay,neg
from advance import direct_table
def read(p):return json.loads(p.read_bytes())
drv=runpy.run_path(str(a.canonical/'screen-one-bose-orbit.py'));model=drv['make_base'](323);baseD=source_table(a.canonical,323)
cohort=read(a.universe);old=read(a.old_clauses)['clauses'];oldbank=read(a.old_bank)['proof_bank'];extra=read(a.additional_bank)
proofby={}
for c in old:
 vals=tuple(map(tuple,c['required_extra_projective_defects']))
 proofby[vals]=oldbank[c['certificate_zero_based']]['proof']
for c in extra['forbidden_conjunctions']:
 vals=tuple(map(tuple,c['required_extra_projective_defects']));proofby[vals]=extra['proof_bank'][c['proof_sha256'][0]]['certificate']
with tempfile.TemporaryDirectory() as td:
 path=Path(td)/'base.json';path.write_text(json.dumps(model))
 tools,allopts=drv['options_after'](path,[])
 # Reuse the expensive immutable geometry catalogue. All filtering, sign and incidence
 # checks for each fixed prefix are still executed by the original options_after function.
 drv['options_after'].__globals__['runpy']=SimpleNamespace(run_path=lambda *args,**kwargs:tools)
 def host(orb,case):
  _,_,_,v,x=sorted(allopts[orb],key=lambda q:(q[3],q[4]))[(case-1)//4]
  v0,a0=tools['PG'][v],tools['PG'][x];sg=(case-1)%4
  return {'orbit':orb,'vertex_a':list(a0),'vertex_v':list(v0),'signs':[sg//2,sg%2]}
 verified=[]
 for ks,row in cohort['first_examples_by_clause'].items():
  k=int(ks);orb1,case1,orb2,case2=row;left,right=host(orb1,case1),host(orb2,case2)
  for h1,h2 in [(left,right),(right,left)]:
   gs,allowed=drv['options_after'](path,[h1])
   v,a0=tuple(h2['vertex_v']),tuple(h2['vertex_a'])
   assert sum(1 for z in allowed[h2['orbit']] if gs['PG'][z[3]]==v and gs['PG'][z[4]]==a0)==1
  vals=tuple(map(tuple,cohort['clause_lookup'][k]));S=dict(baseD);D=dict(baseD)
  for h in (left,right):D=direct_table(D,model['long_orbit_seeds'][h['orbit']],h)
  for d,t in vals:
   assert D[d]==D[neg(d)]==t;S[d]=S[neg(d)]=t
  kind=replay(S,proofby[vals]);verified.append({'clause':k,'signed_pair':row,'category':kind})
assert len(verified)==len(cohort['first_examples_by_clause'])
report={'sample':323,'universe_sha256':sha256(a.universe.read_bytes()).hexdigest(),'distinct_realized_clauses':len(verified),'bidirectional_canonical_host_feasibility_checks':2*len(verified),'geometric_clause_replays':verified,'canonical_source_commit':cohort['canonical_source_commit'],'geometry_source_commit':extra['verification_source_commit'],'ambient_completion_proved':False}
a.output.write_text(json.dumps(report,sort_keys=True,separators=(',',':'))+'\n')
print('Verified both host orders and sparse physical evidence for',len(verified),'realized clauses')

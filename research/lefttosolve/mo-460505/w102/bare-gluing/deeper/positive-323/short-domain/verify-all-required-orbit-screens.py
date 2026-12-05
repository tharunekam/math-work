"""Replay direct and geometric contradictions for the sixteen impossible signed packages."""
import argparse
from importlib.util import spec_from_file_location,module_from_spec
from itertools import combinations
from pathlib import Path
import json,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
def mod(n,f):
 s=spec_from_file_location(n,H/f);m=module_from_spec(s);s.loader.exec_module(m);return m
g=mod('g','verify-nonvector-fragments.py');phy=mod('phy','verify-physical-translated.py')
def load(p):return g.load(H/p)
def main():
 D=g.relations.geometry(load('direct-census.json')['sample_record']);ns=set(load('nonvector-forbidden-sums.json')['nonshort_inputs_including_native_arms'])|{443,326,1058,484,52}
 physical={r['id']:r for r in load('signed-secondary-all-gluing.json')['records'] if r['physical_contradiction']}
 proved=[]
 for id,row in enumerate(load('signed-secondary-census.json')['records']):
  if not row['direct_status'] and id not in physical:continue
  table=dict(D);extra=set()
  for d,t in row['initial_orbits']:
   U=g.relations.differences([0,d,g.sub(t,d)])
   for r in U:g.check(table.setdefault(r,t)==t,'inconsistent premise')
   extra.update(min(u,g.neg[u]) for u in [*U,t])
  if row['direct_status']:
   proof=row['physical_direct'];g.relations.noncollinear(proof['seed'],table);S=g.relations.add_joins(proof['seed'],proof['joins'],table)
   g.check(row['direct_status']==1 and len(S)==28,'incomplete direct overfull proof')
   proved.append([row['initial_orbits'],len(S),'prescribed pairs'])
  else:
   r=physical[id];g.check(r['orbits']==row['initial_orbits'] and r['physical_contradiction'],'wrong package')
   v=phy.verify(table,ns|extra,{'assumed_short':None,'physical_contradiction':r['physical_contradiction']})
   proved.append([r['orbits'],v['certified_points'],v['imported_nonshort_labels'],v['steps_by_type']])
 g.check(len(proved)==16,'incomplete package set');print(json.dumps(proved))
if __name__=='__main__':main()

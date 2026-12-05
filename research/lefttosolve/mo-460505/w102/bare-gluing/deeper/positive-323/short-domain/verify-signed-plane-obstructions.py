"""Independently replay the unconditional impossibility of two further individual signed line orbits."""
from importlib.util import spec_from_file_location,module_from_spec
from pathlib import Path
import argparse,json,sys
sys.dont_write_bytecode=True
H=Path(__file__).resolve().parent
def mod(name,file):
 s=spec_from_file_location(name,H/file);m=module_from_spec(s);s.loader.exec_module(m);return m
g=mod('geometry','verify-nonvector-fragments.py');physical=mod('physical','verify-physical-translated.py')
def add_line(table,r,t):
 T=[0,r,g.sub(t,r)]
 for d in g.relations.differences(T):g.check(table.setdefault(d,t)==t,'incompatible orbit')
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--input',type=Path,default=H/'signed-plane-obstructions.json');a=p.parse_args()
 corpus=g.load(H/'direct-census.json');D=g.relations.geometry(corpus['sample_record']);report=g.load(a.input);out=[]
 for row in report['records']:
  d,t=row['single_initial_hypothesis'];A=dict(D);add_line(A,d,t)
  if row.get('forced_secondary_orbit'):
   obligation=row['forced_secondary_orbit'];seed=obligation['bare_triangle_seed']
   g.relations.noncollinear(seed,D);Q=g.direct(seed,D)
   g.check(sorted(Q)==obligation['native_fragment'] and g.rank_lower_bound(sorted(Q)),'not a mandatory nonvector plane')
   Q=g.relations.add_joins(Q,obligation['witness_joins'],A)
   r=obligation['nonshort_translation'];tri=obligation['common_points']
   g.check(r in D and D[r]!=0,'need a natively nonshort translation')
   g.check(len(set(tri))==3 and all(x in Q and g.sub(x,r) in Q for x in tri),'missing common points')
   k,total=obligation['signed_orbit'];g.check(g.relations.defect(tri)==total and k in g.relations.differences(tri),'wrong inferred line')
   add_line(A,k,total)
  check=physical.verify(A,set(),{'assumed_short':None,'physical_contradiction':row['physical_contradiction']})
  g.check(not check['imported_nonshort_labels'],'unexpected extra premise')
  out.append({'signed_premise':[d,t],'verified_points':check['certified_points'],'physical_rule_counts':check['steps_by_type']})
 print(json.dumps(out))
if __name__=='__main__':main()

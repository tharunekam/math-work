"""Replay disjoint parity cores against sibling physical tables and their signed certificates."""
from pathlib import Path
from unittest.mock import patch
from itertools import combinations
import json,os,sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"checks"))
from verify import check
here=Path(__file__).resolve().parent
def run(m):
 data=json.loads((here/(m+'-cores.json')).read_text());tables=here.parent/('model'+m)/'model'
 packagefile=here.parent/'checks'/(m+'-packages.json')
 seen=set();details=[]
 for c in data['disjoint_xor_cores']:
  labels={x for eq in c for x in eq['planes']}; assert not labels&seen;seen|=labels
  source=Path.read_text
  def read(p,*a,**kw):
   if p.name==m+'-flips.json':return json.dumps({'xor_certificate':c})
   if p.name==m+'-packages.json':return source(packagefile)
   return source(p,*a,**kw)
  with patch.object(Path,'read_text',read):info=check(m,tables)
  details.append([len(labels),info['xor_equations_in_core'],info['inconsistent_relative_sign_assignments_checked']])
 return {'projected_chart_changes_required':len(details),'disjoint_core_sizes':details}
if __name__=='__main__':
 print(json.dumps({m:run(m) for m in sys.argv[1:]},indent=2))

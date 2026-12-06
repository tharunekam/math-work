"""Check the exact block recombination independently of the expensive numeric cuts."""
from pathlib import Path
import json,sys
p=Path(__file__).resolve().parent
name=sys.argv[1]
info=json.loads((p/(name+'-modules.json')).read_text())
values=name+'Values'
full=(p/(name+'Full.lean')).read_text()
ns=full.split('namespace ',1)[1].splitlines()[0]
units=info['modules'][1:-1]
defs='';inputs='';passed=''
for k,m in enumerate(units):
 src=(p/(m['name']+'.lean')).read_text().split(' : PLift (',1)[1].split(') :=',1)[0]
 inputs+=f'    (h{k} : {src})\n'
body=full.split('open W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit\n',1)[1].split('end '+ns+'\n',1)[0]
thm,concl=body.split('theorem registered_group : ',1)
goal=concl.split(' := ',1)[0]
for b in thm.strip().split('\n\n'):
 assert b.startswith('theorem join')
 defs+='  have '+b.removeprefix('theorem ').replace('\n  ','\n    ')+'\n'
for k in range(len(units)):defs=defs.replace(f'unit{k}.down',f'h{k}')
source='module\npublic import '+values+'\npublic import BlockConcatenate\n\n@[expose] public section\nnamespace '+ns+'\nopen W844MiddleSlice4_1.W844Large4 W844MiddleSlice4_1.SegmentSplit\n\ntheorem from_units\n'+inputs+'    : '+goal+' := by\n'+defs+'  exact join0\n\nend '+ns+'\n#print axioms '+ns+'.from_units\n'
(p/(name+'Glue.lean')).write_text(source)

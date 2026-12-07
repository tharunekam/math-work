"""Divide the same reflected proof into bounded-memory compilation units."""
import argparse
import json
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('source',type=Path);a.add_argument('root',type=int);a.add_argument('out',type=Path);a.add_argument('--single-from',type=int,default=1000);q=a.parse_args()
s=q.source.read_text();out=q.out;out.mkdir(exist_ok=True,parents=True)
word='namespace SunA154258.FiniteUpper.Case'+str(q.root)
ns=word.removeprefix('namespace ');tag='SunUpper'+str(q.root)
data,rest=s.split('private theorem row0',1)
(out/(tag+'Data.lean')).write_text(data.replace('public section','@[expose] public section').replace('private def factors','def factors')+'\nend '+ns+'\n')
rows=('private theorem row0'+rest).split('private theorem verified')[0].strip().splitlines()
steps=[tag+'Data'];groups=[]
for k in range(0,len(rows),4):
 name=tag+f'Rows{k//4:02d}';groups.append(name)
 h='module\nprelude\npublic import '+tag+'Data\npublic section\n'+word+'\nset_option maxHeartbeats 12000000\n'
 if k>=q.single_from:
  leaves=[]
  for ix,proof in enumerate(rows[k:k+4],k):
   leaf=tag+f'Row{ix:02d}';leaves.append(leaf);steps.append(leaf)
   (out/(leaf+'.lean')).write_text(h+proof.replace('private theorem','theorem')+'\nend '+ns+'\n')
  (out/(name+'.lean')).write_text('module\nprelude\n'+'\n'.join('public import '+x for x in leaves)+'\n')
 else:
  (out/(name+'.lean')).write_text(h+'\n'.join(row.replace('private theorem','theorem') for row in rows[k:k+4])+'\nend '+ns+'\n')
 steps.append(name)
tail=s[s.index('private theorem verified'):]
name=tag+'Bound';steps.append(name)
(out/(name+'.lean')).write_text('module\nprelude\n'+'\n'.join('public import '+x for x in groups)+'\npublic section\n'+word+'\nset_option maxHeartbeats 12000000\n'+tail)
(out/(tag+'-order.json')).write_text(json.dumps(steps)+'\n')

"""Encode the shared reference rectangles; interval partitions are stored separately."""
import json
from collections import defaultdict
from pathlib import Path
own = Path(__file__).resolve().parent.parent
source = own.parent / 'uniform/group-refs-witness.jsonl'
rows = [json.loads(line) for line in source.read_text().splitlines()]
out = ['import Mathlib.Data.Nat.Basic', '', 'namespace MO121687.FiniteGrid', '',
       'structure Record where', *(f'  {key} : ℕ' for key in ('g','a','c','h','w','capU','capV')),
       '  us : Array ℕ','  vs : Array ℕ','  pointwise : Bool','  deriving Inhabited','']
groups = defaultdict(list)
def array(xs):
    return '#[' + ','.join(map(str,xs)) + ']'
for i,row in enumerate(rows):
    a,c=row['lower']; A,C=row['upper']; u,v=row['caps']
    nums=map(str,[row['g'],a,c,A+1-a,C+1-c,u,v])
    fields=[*nums,array(row.get('us',[])),array(row.get('vs',[])),
            'true' if row['method']=='pointwise' else 'false']
    name=f'r{i:03}'
    out.append('def '+name+' : Record := ⟨'+','.join(fields)+'⟩')
    groups[row['g']].append(name)
out.extend(['','def recordsFor : ℕ → Array Record'])
for g,names in groups.items():
    out.append('  | '+str(g)+' => '+array(names))
out.extend(['  | _ => #[]','','def recordAt (g i : ℕ) : Record := (recordsFor g)[i]?.getD default',
            '', 'end MO121687.FiniteGrid'])
(own/'FiniteGridRecords.lean').write_text('\n'.join(out)+'\n')

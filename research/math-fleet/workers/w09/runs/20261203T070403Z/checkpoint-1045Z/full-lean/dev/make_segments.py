"""Build dimension interval data and partitioned kernel proof tasks."""
import json
from pathlib import Path
from collections import defaultdict
own=Path(__file__).resolve().parent.parent
rs=list(map(json.loads,(own.parent/'uniform/group-refs-witness.jsonl').read_text().splitlines()))
groups=defaultdict(list)
for r in rs:
    groups[r['g']].append(r)

out=['import FiniteGridLicense','','namespace MO121687.FiniteGrid','','set_option maxRecDepth 100000']
for g,rows in sorted(groups.items()):
    intervals=defaultdict(list)
    for i,r in enumerate(rows):
        for k,low,high in r['intervals']:
            intervals[k].append((low,high,i))
    out+=['',f'def data{g:02} : Array (List Segment) := #[']
    for k in range(115):
        xs=sorted(intervals[k])
        out+=['  ['+','.join('⟨%s,%s,%s⟩'%(i,l,h) for l,h,i in xs)+']'+(',' if k<114 else ']')]
out+=['','def dataFor : ℕ → Array (List Segment)']
out+=['  | %d => data%02d'%(g,g) for g in sorted(groups)]
out+=['  | _ => #[]','','def segments (g k : ℕ) := ((dataFor g)[k]?).getD []',
      '','def groupOK (g : ℕ) : Bool := (List.range 115).all fun k =>',
      '  checkSegments g k (upperDim k) (lowerDim g k) (segments g k)',
      '', 'end MO121687.FiniteGrid']
(own/'FiniteGridSegments.lean').write_text('\n'.join(out)+'\n')
def make_proof(name,groups):
    out=['import FiniteGridSegments','','namespace MO121687.FiniteGrid','set_option maxRecDepth 100000',
         'set_option maxHeartbeats 0','']
    for g in groups:
        out += [f'theorem groupOK_{g} : groupOK {g}=true := by decide +kernel']
    out+=['','end MO121687.FiniteGrid']
    (own/(name+'.lean')).write_text('\n'.join(out)+'\n')
make_proof('FiniteLicensePilot', [2,39])
blocks=[]
for low in range(3,39,4):
    high=min(low+3,38)
    name='FiniteLicenses%02d_%02d'%(low,high)
    make_proof(name,range(low,high+1))
    blocks.append(name)
out=['import FiniteLicensePilot',*('import '+name for name in blocks),'import Mathlib.Tactic.IntervalCases',
     '', 'namespace MO121687.FiniteGrid',
     'theorem complete_coverage (g : ℕ) (hg : 2≤g) (hmax : g<40) : groupOK g=true := by',
     '  interval_cases g']
out+=['  · exact groupOK_'+str(g) for g in range(2,40)]
out+=['','end MO121687.FiniteGrid']
(own/'FiniteCoverage.lean').write_text('\n'.join(out)+'\n')


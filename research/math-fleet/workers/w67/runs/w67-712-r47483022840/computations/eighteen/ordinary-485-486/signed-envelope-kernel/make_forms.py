from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys,json
r=Path(__file__).resolve().parent
source=Path(sys.argv[1])
receipt=json.loads(source.read_text())
records=Counter()
for line in receipt['stderr'].splitlines():
    n,i,j,w,*values=map(int,line.split())
    v=dict(zip(combinations_with_replacement(range(3),3),values[9:],strict=True))
    a,b=(w+1)%3,(w+2)%3
    def q(*s):return v[tuple(sorted(s))]
    key=(q(a,a,a),q(a,a,b),q(a,b,b),q(b,b,b),q(w,a,a),q(w,a,b),q(w,b,b),q(w,w,a),q(w,w,b),q(w,w,w))
    records[key]+=1
out=['prelude','import PolarCell','','namespace FleetHelpers.E486EnvelopeForms','open FleetHelpers.PolarCell','']
for i,k in enumerate(sorted(records)):
    out.append('def form%02d : Form := ⟨'%i+', '.join(map(str,k))+'⟩')
    out+=['theorem nonnegative%02d (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :'%i,
          '    0 ≤ value form%02d x y z := by'%i,'  refine sound _ ?_ _ _ _ hx hy hz','  unfold Valid form%02d'%i,'  decide','']
out+=['def e485Canonical : Form := ⟨3858, 246, 186, 1326, 864, -216, 432, 0, 0, 0⟩',
      'theorem e485_nonnegative (x y z : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :',
      '    0 ≤ value e485Canonical x y z := by',
      '  refine sound _ ?_ _ _ _ hx hy hz','  unfold Valid e485Canonical','  decide','']
out+=['end FleetHelpers.E486EnvelopeForms','']+['#print axioms FleetHelpers.E486EnvelopeForms.nonnegative%02d'%i for i in range(len(records))]
out.append('#print axioms FleetHelpers.E486EnvelopeForms.e485_nonnegative')
(r/'Forms.lean').write_text('\n'.join(out)+'\n')
print(len(records),sum(records.values()))

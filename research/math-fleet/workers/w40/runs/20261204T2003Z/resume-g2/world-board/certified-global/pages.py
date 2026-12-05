"""Generate compact, proof-producing page cutpoints for the exact geometric starting board."""
import argparse
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("out",type=Path)
p.add_argument("--first",type=int,default=0)
p.add_argument("--last",type=int,default=770)
p.add_argument("--batch",type=int,default=7)
a=p.parse_args()
assert 0<=a.first<a.last<=770 and a.batch>=1
a.out.mkdir(exist_ok=True,parents=True)
for start in range(a.first,a.last,a.batch):
    stop=min(start+a.batch,a.last)
    prev='Begin' if start==0 else f'Pages{start}'
    text=[f'import {prev}', 'namespace W40CertifiedGlobal', 'open W40Joint W40CertifiedWaves',
          'set_option maxRecDepth 100000','set_option maxHeartbeats 100000000','']
    for i in range(start,stop):
        old='initial' if i==0 else f'b{i}'
        text.extend([f'def b{i+1} : Certified members := advance {i//35} {i%35} {old} (by',
          '  refine ⟨?value, ?equal⟩', '  case equal => conv => lhs; reduce)', ''])
    text+=['end W40CertifiedGlobal',f'#print axioms W40CertifiedGlobal.b{stop}']
    (a.out/f'Pages{stop}.lean').write_text('\n'.join(text)+'\n')

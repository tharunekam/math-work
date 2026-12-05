"""Assemble the single private graph theorem, with exact source slices and hashes."""
from hashlib import sha256
from pathlib import Path
import json,re
D=Path(__file__).resolve().parent
arch=D.parent
near=arch/'w842'
parts=[]; input_hashes={}
def read(p):
    s=p.read_bytes();input_hashes[str(p.relative_to(arch))]=sha256(s).hexdigest()
    return s.decode()
def piece(s):
    cleaned='\n'.join(ln for ln in s.splitlines() if not ln.startswith(('import ','#print axioms '))).strip()
    if cleaned:parts.append(cleaned)
def span(s,a,b):
    return '\n'.join(s.splitlines()[a-1:b])
def module(p):piece(read(p))
def clipped(p,start,stop,tail):
    s=read(p)
    piece(s[s.index(start):s.index(stop)]+'\n'+tail)
w=read(arch/'w253-recovery'/'Repaired.lean')
assert sha256(w.encode()).hexdigest()=='715ece0144aeab7bda0f5b57dad59ce1b80809d5f48e5070b035731f66c6c977'
parts.append(w.splitlines()[0])
piece('''/-!
# The next strip in Erickson's exact-edge-coloring problem

For 10 < c, 3 ≤ m and 2m < c ≤ 5m/2, this research theorem gives a
c-coloring of the countable complete graph in which every infinite vertex
set sees a number of colors different from m.

The marked bipartite necessity is due to @i-qedaudit. The two-class
homogeneous construction follows @ordinarybob, who checked c ≤ 512.
The triangular marker and prime sieve are reused from @tharunekam's
boundary proof, motivated by Ranđelović's rainbow bipartition.
The small-gap computation uses triangle intervals, 923 marked rectangles,
179 two-class colorings and five three-class colorings. The result is
independent of either of the two registered near-range cases.
-/''')
for a,b in [(17,500),(1072,1077)]:piece(span(w,a,b))
piece('end OMA.EricksonBoundary')
for a,b in [(1122,1416),(1421,1448),(1507,1531)]:piece(span(w,a,b))
piece('end OMA.EricksonBoundary')
piece(span(w,1576,1995));piece('end Erickson.Homogeneous')
piece(span(w,2330,2348).replace('private theorem triangle_refutes','theorem triangle_refutes').replace('private theorem small_configuration','theorem small_configuration'))
piece('end OMA.EricksonBoundary')
src=read(D/'three/ThreeTransfer.lean');assert sha256(src.encode()).hexdigest()=='f2fddb48ebaf33e8ad4e237649d03306c50dc8938946ccefb81fa3534bf4c82d';piece(src)
ts=read(arch/'w253-strip/TriangleStrip.lean')
piece(ts[:ts.index('theorem sharp_counterexample')]+ts[ts.index('theorem large_prime_cut'):])
module(D/'RealizeMarker.lean')
module(near/'Intervals.lean');module(near/'Coverage.lean')
clipped(near/'IntervalRows.lean','namespace EricksonInterior','/-- Each table entry','end EricksonInterior')
clipped(near/'Envelope.lean','namespace EricksonInterior','def gaps (','end EricksonInterior')
clipped(near/'ResidualData.lean','namespace EricksonInterior.Residual','def b0 :','end EricksonInterior.Residual')
clipped(near/'ResidualFast.lean','namespace EricksonInterior.Residual','def quick :','end EricksonInterior.Residual')
for s in ['StripBase',*[f'Strip{p}' for p in [3,5,7,11,13,17,19,23]],'StripFamilies','StripResidualKeys','StripResidualBridge']:
    module(D/(s+'.lean'))
for s in ['WitnessKit','WitnessRows','WitnessComplete','WitnessJoin','WitnessStock']:module(D/'witnesses'/(s+'.lean'))
module(D/'DispatchCore.lean');module(D/'AdjacentStock.lean')
result='\n\n'.join(parts)+'\n'
assert result.count('import ')==1 and 'theorem OMA.solution' not in result and 'sorry' not in result
assert len(result.encode())<=512*1024
(D/'PrivateAdjacent.lean').write_text(result)
scope={'target':'EricksonAdjacent.avoid_of_strip','bytes':len(result.encode()),'sha256':sha256(result.encode()).hexdigest(),'inputs':input_hashes,'scope':'Private Mathlib diagnostic candidate. Includes the stock graph bridge; integration must be reported separately from core arithmetic.'}
(D/'private-assembly.json').write_text(json.dumps(scope,indent=2)+'\n')
print(scope['target'],scope['bytes'],scope['sha256'])

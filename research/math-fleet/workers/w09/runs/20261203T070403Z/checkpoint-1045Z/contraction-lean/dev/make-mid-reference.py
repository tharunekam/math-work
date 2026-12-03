"""Generate exact middle reference checks for sizes 12, 13 and 14."""
from pathlib import Path
from fractions import Fraction as F
import sys
d=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(d.parent/'uniform'))
from top_boxes import ref
def arr(x): return '#['+','.join(map(str,x))+']'
def pre(g): return 'c11_2_33' if g==11 else f'ref{g}'
for g in [12,13,14]:
    low=F(114,229)
    vlow=F(650,3893)
    p=pre(g)
    lines=['import CachedGrid','','namespace MO121687.InfiniteGrid','open MO121687.TopBox',
           'set_option maxHeartbeats 0','set_option maxRecDepth 10000000',
           f'def {p}U : Array ℕ := {arr(ref(g,low,229))}',f'def {p}V : Array ℕ := {arr(ref(g,vlow,229))}']
    for l,a,b in [('U',229,114),('V',3893,650)]:
        lines.append(f'theorem {p}{l}_edges : RefOK 229 {a} {b} {g} (weight {p}{l}) := by decide +kernel')
    for j in range(2,3*g+1):
        lines.append(f'theorem {p}_d{j} : certGap {g} {j} 0 0 {g+1} {g+1} {p}U {p}V = true := by decide +kernel')
    lines.append('end MO121687.InfiniteGrid')
    (d/f'MidReference{g}.lean').write_text('\n'.join(lines)+'\n')
out=['import MidReference12','import MidReference13','import MidReference14','import Infinite11D2To33',
     'import ComponentBox','import Mathlib.Tactic.IntervalCases',
     'namespace MO121687.InfiniteGrid','open MO121687.TopBox MO121687.Full']
for g in range(11,15):
    p=pre(g)
    out.append(f'''theorem reference{g}_all (d : ℕ) (h0 : 2≤d) (h1 : d≤{3*g}) :
    certGap {g} d 0 0 {g+1} {g+1} {p}U {p}V = true := by
  interval_cases d''')
    out+=['  · exact '+p+'_d'+str(j) for j in range(2,3*g+1)]
out.append('''theorem infinite_11_14 {n s g : ℕ} (hn : 229 ≤ n) (hs : s ≤ n-1)
    (hmid : n ≤ 2*s+1) (hdense : 34*(s-1)<31*(n-1)) (hlo : 11 ≤ g) (hhi : g ≤ 14) :
    ComponentCertificate (n-g) g 0 s (2*n-2-2*s) := by
  apply qZero_cert_of_hyper (by omega) (by omega) (by omega) (by omega)
  intro d hd hdeg
  interval_cases g''')
for g in range(11,15):
    p=pre(g)
    out.append(f'  · exact middle_hyper_upper_of_certGap hn hs hmid hdense (by decide) {p}U_edges {p}V_edges (reference{g}_all d hd hdeg)')
out+=['end MO121687.InfiniteGrid','#print axioms MO121687.InfiniteGrid.infinite_11_14']
(d/'MidReference.lean').write_text('\n'.join(out)+'\n')

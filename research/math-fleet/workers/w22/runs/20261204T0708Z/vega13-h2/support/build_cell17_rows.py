"""Emit and independently recheck the 130 row witnesses for affine cell 17."""
from pathlib import Path
from fractions import Fraction
from math import lcm
import ast,json,hashlib
here=Path(__file__).resolve().parent
source=here.parent/'geometry/affine-cells/cell17/affine-joint-node0.json'
quads=here.parent/'root/Cell17Quads.lean'
raw=source.read_bytes();d=json.loads(raw)['exact_certificate']
s=quads.read_text().split('def lhs')[0].splitlines()
need=['forms','p0','p1','p2','p3','p4','A','D']
decls={k:next(line for line in s if line.startswith('def '+k+' :')) for k in need}
table=lambda k:ast.literal_eval(decls[k].split(':=')[1].replace('![','[').strip())
forms=table('forms');pols=d['policies'];assert len(forms)==43 and len(pols)==5
collect=[[],[]];total=0
for k,policy in enumerate(pols):
    A=table('p'+str(k));D=table('D')[k]; assert A==policy['coefficients'] and D==policy['denominator']
    assert all(2*sum(A[i][j] for i in range(13))==D for j in range(13))
    for side in range(2):
        ls=[]
        for i,item in enumerate(policy['row_capacity_identities']):
            proof=item[side];target=A[i] if side==0 else [D*int(i==j)-A[i][j] for j in range(13)]
            assert target==proof['target']
            terms=[(Fraction(e['multiplier']),e['form']) for e in proof['terms']]
            assert all(a>=0 and 0<=j<43 for a,j in terms)
            den=lcm(*(a.denominator for a,_ in terms));nterms=[(int(n*den),j) for n,j in terms]
            assert all(den*z>=sum(n*forms[j][c] for n,j in nterms) for c,z in enumerate(target))
            ls.append('⟨'+str(den)+', ['+', '.join(f'({n}, {j})' for n,j in nterms)+']⟩')
            total+=len(terms)
        collect[side].append('!['+', '.join(ls)+']')
head=f'''import AffineCapacity
import Mathlib.Data.Fin.VecNotation

/-!
# Five cell-17 selectors satisfy all 130 individual row bounds

The integer identities are generated from exact certificate
SHA256 {hashlib.sha256(raw).hexdigest()}. Their {total}
nonnegative sparse coefficients encode all 130 row bounds; column equalities
are checked at the same time. The matrix and form vectors are definitionally
identical to the separate cell-17 energy certificate.
-/

namespace W22Vega13.Cell17Capacity

open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineSelectors

'''
out=[head]+[decls[k]+'\n\n' for k in need]
for name,data in zip(['lower','upper'],collect):
    out.append('def '+name+' : Fin 5 → Fin 13 → Implication 43 :=\n  !['+',\n    '.join(data)+']\n\n')
out.append('''set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
theorem checked : ∀ k, checkPolicy forms (D k) (A k) (lower k) (upper k) = true := by
  decide +kernel

theorem rows (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) :
    ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i := by
  intro k
  exact (checkPolicy_sound forms (D k) (A k) (lower k) (upper k) x hx hf (checked k)).2.2

#print axioms checked
#print axioms rows

end W22Vega13.Cell17Capacity
''');(here/'Cell17Capacity.lean').write_text(''.join(out))

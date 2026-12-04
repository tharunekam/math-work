"""Compile a root affine packet to transparent integer matrices (no stored residuals)."""
from fractions import Fraction as F
from pathlib import Path
import argparse, hashlib, json, math
HERE=Path(__file__).resolve().parent
EDGES=[(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)]
def vec(xs):return '!['+', '.join(str(i)for i in xs)+']'
def lv(xs):return '['+', '.join(str(i)for i in xs)+']'
def main(src,out):
    raw=src.read_bytes();d=json.loads(raw);c=d['nodes'][0]['certificate'];assert len(d['nodes'])==1 and d['nodes'][0]['kind']=='affine_selector'
    policies=c['policies'];m=len(policies);n=len(d['base_forms'])+len(d['cell_forms']);t=c['nonnegative_terms']
    # D_cleared * sum a_i * (S^2 - 25 Q(A_i x)/D_i^2)
    # becomes sum b_i * (D_i^2 S^2 - 25 Q(A_i x)).
    sc=math.lcm(*(q['denominator']**2 for q in policies));weights=[q['numerator']*(sc//q['denominator']**2) for q in policies]
    assert all(x>0 for x in weights)
    pp=[(sc*v['numerator'],*v['indices']) for v in t if v['kind']=='linear_product']
    sq=[(sc*v['numerator'],[F(x)for x in v['linear_coefficients']])for v in t if v['kind']=='square']
    assert all(z.denominator==1 for _,a in sq for z in a)
    den=sum(sc*v['numerator'] for v in t if v['kind']=='density');assert den==0,'density requires graph-specific hypothesis'
    masks=[sum(1<<j for j in range(13)if (min(i,j),max(i,j)) in EDGES) for i in range(13)]
    text='''import AffineEnergy
import Mathlib.Data.Fin.VecNotation

/-! A complete quadratic certificate from the affine packet, including the
recomputed graph pullbacks. The capacity certificate is a separate obligation.
Packet SHA256: HASH. -/

namespace W22Vega13.CellCCAffine

open scoped BigOperators
open QuadraticCertificate AffineEnergy AffineSelectors
'''.replace('CC',str(d['outer_cell'])).replace('HASH',hashlib.sha256(raw).hexdigest())
    text+='\ndef masks : Fin 13 → ℕ := '+vec(masks)+'\n'
    text+='def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true\ninstance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))\n'
    fmt=lambda rows:vec([vec(row)for row in rows])
    text+=f'\ndef forms : Fin {n} → Linear 13 := '+fmt([f['coefficients']for f in d['base_forms']+d['cell_forms']])+'\n'
    for k,p in enumerate(policies):text+=f'\ndef p{k} : Quadratic 13 := '+fmt(p['coefficients'])+'\n'
    text+=f'\ndef A : Fin {m} → Quadratic 13 := '+vec(['p'+str(k)for k in range(m)])+'\n'
    text+=f'def D : Fin {m} → ℕ := '+vec([q['denominator']for q in policies])+'\n'
    text+=f'def b : Fin {m} → ℕ := '+vec(weights)+'\n'
    text+=f'\ndef pt : List (ProductTerm {n}) := '+lv(['('+', '.join(map(str,v))+')'for v in pp])+'\n'
    text+='def st : List (SquareTerm 13) := '+lv(['('+str(a)+', '+vec([int(z)for z in row])+')'for a,row in sq])+'\n'
    text+='''
def lhs : Quadratic 13 := sumMatrices Finset.univ fun k => scale (b k) (margin graph (D k) (A k))
def zeroQ : Quadratic 13 := fun _ _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem certificate : check lhs forms pt st 0 zeroQ = true := by decide +kernel

theorem margin_nonneg (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ k, 0 ≤ evalLinear (forms k) x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin graph (D k) (A k)) x := by
  have hz : 0 ≤ eval zeroQ x := by
    simp only [zeroQ, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero, le_refl]
  have h := check_sound lhs forms pt st 0 zeroQ x hx hf hz certificate
  simpa only [lhs, eval_sumMatrices, eval_scale] using h

set_option maxRecDepth 100000 in
theorem sparse_half_of_rows (x : Fin 13 → ℝ) (hs : (∑ j, x j) = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ k, 0 ≤ evalLinear (forms k) x)
    (hr : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy graph s ≤ 1 :=
  half_of_integer_margins graph x hs A D b (by decide +kernel) (by decide +kernel)
    (by decide +kernel) hr (margin_nonneg x hx hf)

#print axioms certificate
#print axioms sparse_half_of_rows

end W22Vega13.CellCCAffine
'''.replace('CC',str(d['outer_cell']))
    out.write_text(text);print('Generated',out.name,out.stat().st_size,'bytes;',m,'policies;',len(pp),'products;',len(sq),'squares;',sc,'clearing factor')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('packet',type=Path);p.add_argument('out',type=Path);a=p.parse_args();main(a.packet,a.out)

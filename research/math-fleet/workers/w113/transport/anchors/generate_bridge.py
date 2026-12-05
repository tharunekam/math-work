import json
from pathlib import Path
d = Path(__file__).resolve().parent
edges = [(0,2),(0,3),(1,3),(1,4),(2,4),(0,5),(0,8),(1,5),(1,8),(2,6),(2,9),(3,6),(3,9),(4,7),(4,10),(5,6),(6,7),(7,8),(8,9),(9,10),(5,10),(5,11),(7,11),(9,11),(11,12),(6,12),(8,12),(10,12)]
masks=[sum(1<<j for j in range(13) if (i,j) in edges or (j,i) in edges) for i in range(13)]
assert masks==[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
body = """import AnchorRadius
import H1N3AnchorNumbers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace N3Anchor
open scoped BigOperators
open Finset
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def masks : Array Nat := #[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def G (i j : Fin 13) : Prop := ((masks[i.val]?).getD 0).testBit j.val = true
instance : DecidableRel G := fun i j => inferInstanceAs (Decidable (_ = true))

noncomputable def vector (d : Nat) (x : Array Nat) (i : Fin 13) : ℝ := (coord x i.val : ℝ) / d

"""
body += 'private theorem sum13 {T : Type*} [AddCommMonoid T] (f : Fin 13 → T) : (∑ i, f i) = '+ ' + '.join(f'f {i}' for i in range(13))+' := by\n  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl\n\n'
body += """private theorem vector_mass (d : Nat) (x : Array Nat) :
    (∑ i, vector d x i) = (mass x : ℝ) / d := by
  simp only [sum13, vector, mass, Nat.cast_add, add_div] <;> rfl

"""
for i in range(13):
    row=' + '.join('v '+str(j) for j in range(13) if masks[i]>>j&1)
    body += f'private theorem row{i} (v : Fin 13 → ℝ) : (∑ j, if G {i} j then v {i} * v j else 0) = v {i} * ({row}) := by\n'
    rw=[]
    for j in range(13):
        rw.append(f'if_pos (by decide : G {i} {j})' if masks[i]>>j&1 else f'if_neg (by decide : ¬ G {i} {j})')
    body+='  rw [sum13]\n  simp only ['+', '.join(rw)+']\n  ring\n'
body += '\nprivate theorem vector_cost (d : Nat) (x : Array Nat) :\n    VegaTransport.form G (vector d x) (vector d x) = (orderedCost x : ℝ) / (d : ℝ)^2 := by\n  unfold VegaTransport.form\n  rw [sum13, '+', '.join('row'+str(i) for i in range(13))+']\n'
# Fix the Fin indices before ring reifies each coordinate as a polynomial variable.
for i in range(13):
    body += f'  have v{i} : vector d x {i} = (coord x {i} : ℝ) / d := rfl\n'
body += '  simp only [' + ', '.join('v' + str(i) for i in range(13)) + ', orderedCost, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]\n  ring\n'
body += """
theorem sparse_half_near_anchor {g : List Anchor} (hg : g ∈ groups) {a : Anchor} (ha : a ∈ g)
    (v : Fin 13 → ℝ) (hv : ∀ i, 0 ≤ v i) (hm : ∑ i, v i = 1)
    (hd : (∑ i, |vector a.denominator a.center i - v i|) ≤ 42/3025) :
    ∃ t : Fin 13 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      VegaTransport.form G t t ≤ 1/25 := by
  have h := valid_of_mem hg ha
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hd0, _⟩, _⟩, hw1⟩, hs1⟩, hcap⟩, hcost⟩ := h
  have hp : (0:ℝ) < a.denominator := by exact_mod_cast hd0
  apply VegaTransport.sparse_half_in_anchor_ball G (vector a.denominator a.center)
      (vector a.denominator a.numerator) v
  · intro i
    unfold vector
    positivity
  · intro i
    apply div_le_div_of_nonneg_right _ hp.le
    exact_mod_cast hcap i.val (List.mem_range.mpr i.isLt)
  · exact hv
  · rw [vector_mass, hw1, div_self hp.ne']
  · exact hm
  · rw [vector_mass, div_eq_iff hp.ne']
    have he : (2:ℝ) * (mass a.numerator : ℝ) = a.denominator := by exact_mod_cast hs1
    linarith
  · rw [vector_cost, div_le_iff₀ (sq_pos_of_pos hp)]
    have he : (121:ℝ) * (orderedCost a.numerator : ℝ) ≤ 4 * (a.denominator:ℝ)^2 := by exact_mod_cast hcost
    linarith
  · exact hd

end N3Anchor

#print axioms N3Anchor.sparse_half_near_anchor
"""
(d/'AnchorBridge.lean').write_text(body)

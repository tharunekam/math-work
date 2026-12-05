import AnchorRadius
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

private theorem sum13 {T : Type*} [AddCommMonoid T] (f : Fin 13 → T) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

private theorem vector_mass (d : Nat) (x : Array Nat) :
    (∑ i, vector d x i) = (mass x : ℝ) / d := by
  simp only [sum13, vector, mass, Nat.cast_add, add_div] <;> rfl

private theorem row0 (v : Fin 13 → ℝ) : (∑ j, if G 0 j then v 0 * v j else 0) = v 0 * (v 2 + v 3 + v 5 + v 8) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 0 0), if_neg (by decide : ¬ G 0 1), if_pos (by decide : G 0 2), if_pos (by decide : G 0 3), if_neg (by decide : ¬ G 0 4), if_pos (by decide : G 0 5), if_neg (by decide : ¬ G 0 6), if_neg (by decide : ¬ G 0 7), if_pos (by decide : G 0 8), if_neg (by decide : ¬ G 0 9), if_neg (by decide : ¬ G 0 10), if_neg (by decide : ¬ G 0 11), if_neg (by decide : ¬ G 0 12)]
  ring
private theorem row1 (v : Fin 13 → ℝ) : (∑ j, if G 1 j then v 1 * v j else 0) = v 1 * (v 3 + v 4 + v 5 + v 8) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 1 0), if_neg (by decide : ¬ G 1 1), if_neg (by decide : ¬ G 1 2), if_pos (by decide : G 1 3), if_pos (by decide : G 1 4), if_pos (by decide : G 1 5), if_neg (by decide : ¬ G 1 6), if_neg (by decide : ¬ G 1 7), if_pos (by decide : G 1 8), if_neg (by decide : ¬ G 1 9), if_neg (by decide : ¬ G 1 10), if_neg (by decide : ¬ G 1 11), if_neg (by decide : ¬ G 1 12)]
  ring
private theorem row2 (v : Fin 13 → ℝ) : (∑ j, if G 2 j then v 2 * v j else 0) = v 2 * (v 0 + v 4 + v 6 + v 9) := by
  rw [sum13]
  simp only [if_pos (by decide : G 2 0), if_neg (by decide : ¬ G 2 1), if_neg (by decide : ¬ G 2 2), if_neg (by decide : ¬ G 2 3), if_pos (by decide : G 2 4), if_neg (by decide : ¬ G 2 5), if_pos (by decide : G 2 6), if_neg (by decide : ¬ G 2 7), if_neg (by decide : ¬ G 2 8), if_pos (by decide : G 2 9), if_neg (by decide : ¬ G 2 10), if_neg (by decide : ¬ G 2 11), if_neg (by decide : ¬ G 2 12)]
  ring
private theorem row3 (v : Fin 13 → ℝ) : (∑ j, if G 3 j then v 3 * v j else 0) = v 3 * (v 0 + v 1 + v 6 + v 9) := by
  rw [sum13]
  simp only [if_pos (by decide : G 3 0), if_pos (by decide : G 3 1), if_neg (by decide : ¬ G 3 2), if_neg (by decide : ¬ G 3 3), if_neg (by decide : ¬ G 3 4), if_neg (by decide : ¬ G 3 5), if_pos (by decide : G 3 6), if_neg (by decide : ¬ G 3 7), if_neg (by decide : ¬ G 3 8), if_pos (by decide : G 3 9), if_neg (by decide : ¬ G 3 10), if_neg (by decide : ¬ G 3 11), if_neg (by decide : ¬ G 3 12)]
  ring
private theorem row4 (v : Fin 13 → ℝ) : (∑ j, if G 4 j then v 4 * v j else 0) = v 4 * (v 1 + v 2 + v 7 + v 10) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 4 0), if_pos (by decide : G 4 1), if_pos (by decide : G 4 2), if_neg (by decide : ¬ G 4 3), if_neg (by decide : ¬ G 4 4), if_neg (by decide : ¬ G 4 5), if_neg (by decide : ¬ G 4 6), if_pos (by decide : G 4 7), if_neg (by decide : ¬ G 4 8), if_neg (by decide : ¬ G 4 9), if_pos (by decide : G 4 10), if_neg (by decide : ¬ G 4 11), if_neg (by decide : ¬ G 4 12)]
  ring
private theorem row5 (v : Fin 13 → ℝ) : (∑ j, if G 5 j then v 5 * v j else 0) = v 5 * (v 0 + v 1 + v 6 + v 10 + v 11) := by
  rw [sum13]
  simp only [if_pos (by decide : G 5 0), if_pos (by decide : G 5 1), if_neg (by decide : ¬ G 5 2), if_neg (by decide : ¬ G 5 3), if_neg (by decide : ¬ G 5 4), if_neg (by decide : ¬ G 5 5), if_pos (by decide : G 5 6), if_neg (by decide : ¬ G 5 7), if_neg (by decide : ¬ G 5 8), if_neg (by decide : ¬ G 5 9), if_pos (by decide : G 5 10), if_pos (by decide : G 5 11), if_neg (by decide : ¬ G 5 12)]
  ring
private theorem row6 (v : Fin 13 → ℝ) : (∑ j, if G 6 j then v 6 * v j else 0) = v 6 * (v 2 + v 3 + v 5 + v 7 + v 12) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 6 0), if_neg (by decide : ¬ G 6 1), if_pos (by decide : G 6 2), if_pos (by decide : G 6 3), if_neg (by decide : ¬ G 6 4), if_pos (by decide : G 6 5), if_neg (by decide : ¬ G 6 6), if_pos (by decide : G 6 7), if_neg (by decide : ¬ G 6 8), if_neg (by decide : ¬ G 6 9), if_neg (by decide : ¬ G 6 10), if_neg (by decide : ¬ G 6 11), if_pos (by decide : G 6 12)]
  ring
private theorem row7 (v : Fin 13 → ℝ) : (∑ j, if G 7 j then v 7 * v j else 0) = v 7 * (v 4 + v 6 + v 8 + v 11) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 7 0), if_neg (by decide : ¬ G 7 1), if_neg (by decide : ¬ G 7 2), if_neg (by decide : ¬ G 7 3), if_pos (by decide : G 7 4), if_neg (by decide : ¬ G 7 5), if_pos (by decide : G 7 6), if_neg (by decide : ¬ G 7 7), if_pos (by decide : G 7 8), if_neg (by decide : ¬ G 7 9), if_neg (by decide : ¬ G 7 10), if_pos (by decide : G 7 11), if_neg (by decide : ¬ G 7 12)]
  ring
private theorem row8 (v : Fin 13 → ℝ) : (∑ j, if G 8 j then v 8 * v j else 0) = v 8 * (v 0 + v 1 + v 7 + v 9 + v 12) := by
  rw [sum13]
  simp only [if_pos (by decide : G 8 0), if_pos (by decide : G 8 1), if_neg (by decide : ¬ G 8 2), if_neg (by decide : ¬ G 8 3), if_neg (by decide : ¬ G 8 4), if_neg (by decide : ¬ G 8 5), if_neg (by decide : ¬ G 8 6), if_pos (by decide : G 8 7), if_neg (by decide : ¬ G 8 8), if_pos (by decide : G 8 9), if_neg (by decide : ¬ G 8 10), if_neg (by decide : ¬ G 8 11), if_pos (by decide : G 8 12)]
  ring
private theorem row9 (v : Fin 13 → ℝ) : (∑ j, if G 9 j then v 9 * v j else 0) = v 9 * (v 2 + v 3 + v 8 + v 10 + v 11) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 9 0), if_neg (by decide : ¬ G 9 1), if_pos (by decide : G 9 2), if_pos (by decide : G 9 3), if_neg (by decide : ¬ G 9 4), if_neg (by decide : ¬ G 9 5), if_neg (by decide : ¬ G 9 6), if_neg (by decide : ¬ G 9 7), if_pos (by decide : G 9 8), if_neg (by decide : ¬ G 9 9), if_pos (by decide : G 9 10), if_pos (by decide : G 9 11), if_neg (by decide : ¬ G 9 12)]
  ring
private theorem row10 (v : Fin 13 → ℝ) : (∑ j, if G 10 j then v 10 * v j else 0) = v 10 * (v 4 + v 5 + v 9 + v 12) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 10 0), if_neg (by decide : ¬ G 10 1), if_neg (by decide : ¬ G 10 2), if_neg (by decide : ¬ G 10 3), if_pos (by decide : G 10 4), if_pos (by decide : G 10 5), if_neg (by decide : ¬ G 10 6), if_neg (by decide : ¬ G 10 7), if_neg (by decide : ¬ G 10 8), if_pos (by decide : G 10 9), if_neg (by decide : ¬ G 10 10), if_neg (by decide : ¬ G 10 11), if_pos (by decide : G 10 12)]
  ring
private theorem row11 (v : Fin 13 → ℝ) : (∑ j, if G 11 j then v 11 * v j else 0) = v 11 * (v 5 + v 7 + v 9 + v 12) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 11 0), if_neg (by decide : ¬ G 11 1), if_neg (by decide : ¬ G 11 2), if_neg (by decide : ¬ G 11 3), if_neg (by decide : ¬ G 11 4), if_pos (by decide : G 11 5), if_neg (by decide : ¬ G 11 6), if_pos (by decide : G 11 7), if_neg (by decide : ¬ G 11 8), if_pos (by decide : G 11 9), if_neg (by decide : ¬ G 11 10), if_neg (by decide : ¬ G 11 11), if_pos (by decide : G 11 12)]
  ring
private theorem row12 (v : Fin 13 → ℝ) : (∑ j, if G 12 j then v 12 * v j else 0) = v 12 * (v 6 + v 8 + v 10 + v 11) := by
  rw [sum13]
  simp only [if_neg (by decide : ¬ G 12 0), if_neg (by decide : ¬ G 12 1), if_neg (by decide : ¬ G 12 2), if_neg (by decide : ¬ G 12 3), if_neg (by decide : ¬ G 12 4), if_neg (by decide : ¬ G 12 5), if_pos (by decide : G 12 6), if_neg (by decide : ¬ G 12 7), if_pos (by decide : G 12 8), if_neg (by decide : ¬ G 12 9), if_pos (by decide : G 12 10), if_pos (by decide : G 12 11), if_neg (by decide : ¬ G 12 12)]
  ring

private theorem vector_cost (d : Nat) (x : Array Nat) :
    VegaTransport.form G (vector d x) (vector d x) = (orderedCost x : ℝ) / (d : ℝ)^2 := by
  unfold VegaTransport.form
  rw [sum13, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12]
  have v0 : vector d x 0 = (coord x 0 : ℝ) / d := rfl
  have v1 : vector d x 1 = (coord x 1 : ℝ) / d := rfl
  have v2 : vector d x 2 = (coord x 2 : ℝ) / d := rfl
  have v3 : vector d x 3 = (coord x 3 : ℝ) / d := rfl
  have v4 : vector d x 4 = (coord x 4 : ℝ) / d := rfl
  have v5 : vector d x 5 = (coord x 5 : ℝ) / d := rfl
  have v6 : vector d x 6 = (coord x 6 : ℝ) / d := rfl
  have v7 : vector d x 7 = (coord x 7 : ℝ) / d := rfl
  have v8 : vector d x 8 = (coord x 8 : ℝ) / d := rfl
  have v9 : vector d x 9 = (coord x 9 : ℝ) / d := rfl
  have v10 : vector d x 10 = (coord x 10 : ℝ) / d := rfl
  have v11 : vector d x 11 = (coord x 11 : ℝ) / d := rfl
  have v12 : vector d x 12 = (coord x 12 : ℝ) / d := rfl
  simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, orderedCost, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv]
  ring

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

import PairPacking
import CanonicalTransposition

/-! A finite packing bound in the edge count of the official hypercube.
A predicted row has the same cardinality as the corresponding set of directed
edge incidences. Its errors are counted on the other coordinate directions. -/

open SimpleGraph
open scoped BigOperators Classical

namespace MathFleet.W58.CanonicalPacking

open MathFleet.W58.Transposition (Cube flip edgeAt)

variable {n : ℕ}

noncomputable def flag (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) : Bool :=
  decide (edgeAt H v i)

def shift (i : Fin n) : Equiv.Perm (Cube n) where
  toFun v := flip v i
  invFun v := flip v i
  left_inv v := Transposition.flip_twice v i
  right_inv v := Transposition.flip_twice v i

def equalMass (H : SimpleGraph (Cube n)) (B : Fin n → Cube n → Bool) : Prop :=
  ∀ i, (∑ v, PairPacking.bit (B i v)) = ∑ v, PairPacking.bit (flag H i v)

noncomputable def errors (H : SimpleGraph (Cube n)) (B : Fin n → Cube n → Bool) : ℤ :=
  ∑ i, ∑ j, PairPacking.off i j (∑ v, PairPacking.bit (B i v != flag H i (flip v j)))

private theorem sum_flag (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n) :
    (∑ i, ∑ v, PairPacking.bit (flag H i v)) = 2 * (H.edgeSet.ncard : ℤ) := by
  have same (p : Prop) : PairPacking.bit (decide p) = (Transposition.bit p : ℤ) := by
    by_cases h : p <;> simp [PairPacking.bit, Transposition.bit, h]
  calc
    _ = ((∑ i, Transposition.dirTotal H i : ℕ) : ℤ) := by
      simp [flag, Transposition.dirTotal, same]
    _ = _ := by simp [Transposition.total_eq_twice_edges H hH]

theorem edge_bound (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) (B : Fin n → Cube n → Bool)
    (hB : equalMass H B) (r : ℤ) (hr : 0 ≤ r) :
    2 * r * (4 * (H.edgeSet.ncard : ℤ) - (n : ℤ) * 2 ^ n) ≤
      (2 : ℤ) ^ n * (r * (r + 1)) + errors H B := by
  have hf (v : Cube n) (i j : Fin n) (hij : i ≠ j) :
      ¬ (flag H i v = true ∧ flag H j v = true ∧
        flag H i (shift j v) = true ∧ flag H j (shift i v) = true) := by
    rintro ⟨a, b, c, d⟩
    apply Transposition.noSquare_of_free H hfree v i j hij
    exact ⟨of_decide_eq_true a, of_decide_eq_true b,
      of_decide_eq_true d, of_decide_eq_true c⟩
  have h := PairPacking.block_packing (flag H) B shift hf hB r hr
  rw [sum_flag H hH] at h
  have card : Fintype.card (Cube n) = 2 ^ n := by simp [Cube]
  simp only [Fintype.card_fin, card, Nat.cast_pow, Nat.cast_ofNat] at h
  change 2 * r * (2 * (2 * (H.edgeSet.ncard : ℤ)) - (n : ℤ) * 2 ^ n) ≤
    (2 : ℤ) ^ n * (r * (r + 1)) + errors H B at h
  linarith only [h]

/-- Sharp at zero prediction error. The excess above half is at most one
direction's half-density contribution. -/
theorem zero_error_bound (H : SimpleGraph (Cube n)) (hH : H ≤ hypercube n)
    (hfree : ¬ cycleGraph 4 ⊑ H) (B : Fin n → Cube n → Bool)
    (hB : equalMass H B) (hz : errors H B = 0) :
    4 * (H.edgeSet.ncard : ℤ) ≤ ((n : ℤ) + 1) * 2 ^ n := by
  have h := edge_bound H hH hfree B hB 1 (by decide)
  rw [hz] at h
  linarith only [h]

#print axioms edge_bound
#print axioms zero_error_bound

end MathFleet.W58.CanonicalPacking

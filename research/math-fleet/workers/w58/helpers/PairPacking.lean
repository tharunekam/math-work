import Mathlib

/-!
# A finite packing bound for predictions of translated edge indicators

The set of axes on which both an edge and its predictor are present has
a simple pair count. Every pair of these axes forces a prediction error
on one of the two translated edges. Integrality gives a family of linear
inequalities, including the sharp zero-error bound.
-/

open scoped BigOperators Classical

namespace MathFleet.W58.PairPacking

def bit (b : Bool) : ℤ := if b then 1 else 0

private theorem face_charge : ∀ p q a b u v : Bool,
    ¬ (p = true ∧ q = true ∧ u = true ∧ v = true) →
    bit (p && a) * bit (q && b) ≤ bit (a && !u) + bit (b && !v) := by
  decide +kernel

private theorem square_bit : ∀ a b : Bool, bit (a && b) * bit (a && b) = bit (a && b) := by
  decide +kernel

private theorem union_bound : ∀ a b : Bool, bit a + bit b ≤ 1 + bit (a && b) := by
  decide +kernel

private theorem error_identity : ∀ a b : Bool,
    2 * bit (a && !b) = bit (a != b) + bit a - bit b := by
  decide +kernel

variable {I : Type*} [Fintype I] [DecidableEq I]

def off (i j : I) (v : ℤ) : ℤ := if i = j then 0 else v

/-- Pointwise pair packing. Indices are directions, P are the root edges,
B are the predictions, and U i j is the opposite i-edge in square i,j. -/
theorem vertex_packing (P B : I → Bool) (U : I → I → Bool)
    (hf : ∀ i j, i ≠ j → ¬ (P i = true ∧ P j = true ∧ U i j = true ∧ U j i = true))
    (r : ℤ) (hr : 0 ≤ r) :
    2 * r * ((∑ i, bit (P i)) + (∑ i, bit (B i)) - Fintype.card I) ≤
      r * (r + 1) + 2 * ∑ i, ∑ j, off i j (bit (B i && !U i j)) := by
  let z (i : I) := bit (P i && B i)
  let miss (i j : I) := off i j (bit (B i && !U i j))
  have pair (i j : I) :
      z i * z j ≤ (if i = j then z i else 0) + miss i j + miss j i := by
    by_cases hij : i = j
    · subst j
      simp [miss, off, z, square_bit]
    · simpa [z, miss, off, hij, Ne.symm hij] using
        face_charge (P i) (P j) (B i) (B j) (U i j) (U j i) (hf i j hij)
  have double := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun j _ => pair i j))
  have swap : (∑ i, ∑ j, miss j i) = ∑ i, ∑ j, miss i j := Finset.sum_comm
  have diag : (∑ i : I, ∑ j : I, if i = j then z i else 0) = ∑ i, z i := by simp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    diag, swap] at double
  let total := ∑ i, z i
  have integral : 0 ≤ (total - r) * (total - r - 1) := by
    by_cases h : total ≤ r
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset I))
    (fun i _ => union_bound (P i) (B i))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at lower
  change (∑ i, bit (P i)) + (∑ i, bit (B i)) ≤ (Fintype.card I : ℤ) + total at lower
  change total * total ≤ total + (∑ i, ∑ j, miss i j) + (∑ i, ∑ j, miss i j) at double
  change _ ≤ r * (r + 1) + 2 * ∑ i, ∑ j, miss i j
  nlinarith [mul_nonneg hr (sub_nonneg.mpr lower)]

variable {V : Type*} [Fintype V]

/-- Equal mass converts a one-sided prediction error into half of the
symmetric disagreement. -/
theorem directional_balance (P B : V → Bool) (R : Equiv.Perm V)
    (hm : (∑ x, bit (B x)) = ∑ x, bit (P x)) :
    2 * (∑ x, bit (B x && !P (R x))) = ∑ x, bit (B x != P (R x)) := by
  have eq := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
    (fun x _ => error_identity (B x) (P (R x)))
  have hperm : (∑ x, bit (P (R x))) = ∑ x, bit (P x) :=
    Equiv.sum_comp R (fun x => bit (P x))
  simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hm, hperm, add_sub_cancel_right] using eq

/-- Finite graph bound with arbitrary equal-mass binary row predictions.
When every off-diagonal prediction is exact, r=1 gives a density of at
most (k+1)/(2k) on a block of k directions. -/
theorem block_packing (P B : I → V → Bool) (R : I → Equiv.Perm V)
    (hf : ∀ x i j, i ≠ j → ¬ (P i x = true ∧ P j x = true ∧
      P i (R j x) = true ∧ P j (R i x) = true))
    (hm : ∀ i, (∑ x, bit (B i x)) = ∑ x, bit (P i x))
    (r : ℤ) (hr : 0 ≤ r) :
    2 * r * (2 * (∑ i, ∑ x, bit (P i x)) - (Fintype.card I : ℤ) * Fintype.card V) ≤
      (Fintype.card V : ℤ) * (r * (r + 1)) +
        ∑ i, ∑ j, off i j (∑ x, bit (B i x != P i (R j x))) := by
  let miss (i j : I) (x : V) := off i j (bit (B i x && !P i (R j x)))
  have per (i j : I) :
      2 * (∑ x, miss i j x) = off i j (∑ x, bit (B i x != P i (R j x))) := by
    by_cases h : i = j
    · simp [miss, off, h]
    · simpa only [miss, off, if_neg h] using directional_balance (P i) (B i) (R j) (hm i)
  have reorder (f : I → V → ℤ) : (∑ x, ∑ i, f i x) = ∑ i, ∑ x, f i x :=
    Finset.sum_comm
  have reorder3 : (∑ x, ∑ i, ∑ j, miss i j x) = ∑ i, ∑ j, ∑ x, miss i j x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have err : 2 * (∑ x, ∑ i, ∑ j, miss i j x) =
      ∑ i, ∑ j, off i j (∑ x, bit (B i x != P i (R j x))) := by
    rw [reorder3, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => per i j)
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ =>
    vertex_packing (fun i => P i x) (fun i => B i x) (fun i j => P i (R j x))
      (hf x) r hr)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  have constant_sum :
      r * ((Fintype.card V : ℤ) * r + (Fintype.card V : ℤ) * 1) =
        (Fintype.card V : ℤ) * (r * (r + 1)) := by ring
  rw [constant_sum] at total
  change 2 * r * ((∑ x, ∑ i, bit (P i x)) + (∑ x, ∑ i, bit (B i x)) -
      (Fintype.card V : ℤ) * Fintype.card I) ≤
    (Fintype.card V : ℤ) * (r * (r + 1)) + 2 * (∑ x, ∑ i, ∑ j, miss i j x) at total
  rw [err, reorder (fun i x => bit (P i x)), reorder (fun i x => bit (B i x))] at total
  simp_rw [hm] at total
  linarith only [total]

#print axioms vertex_packing
#print axioms directional_balance
#print axioms block_packing

end MathFleet.W58.PairPacking

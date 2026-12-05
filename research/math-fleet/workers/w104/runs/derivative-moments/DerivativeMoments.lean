import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Binary power derivatives have even fibres. Their second and third integer
moments therefore detect the upper bound four without a maximum over outputs. -/

namespace A401119.DerivativeMoments

open Finset

variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

def multiplicity (d : ℕ) (a b : K) : ℕ :=
  (univ.filter fun x : K => (x+a)^d+x^d=b).card

theorem even_multiplicity (d : ℕ) (a b : K) (ha : a ≠ 0) :
    Even (multiplicity d a b) := by
  classical
  let s := univ.filter fun x : K => (x+a)^d+x^d=b
  let e := Fintype.equivFin K
  let p (x : K) := e x < e (x+a)
  have hs (x : K) : x ∈ s ↔ x+a ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, CharTwo.add_cancel_right]
    rw [add_comm (x^d) ((x+a)^d)]
  have hn (x : K) : e x ≠ e (x+a) := by
    intro h
    apply ha
    have he : x + a = x + 0 := by simpa using (e.injective h).symm
    exact add_left_cancel he
  have hp (x : K) : p x ↔ ¬p (x+a) := by
    dsimp only [p]
    rw [CharTwo.add_cancel_right]
    have := hn x
    omega
  have hsame : (s.filter p).card = (s.filter fun x => ¬ p x).card := by
    apply Finset.card_bijective (fun x : K => x+a)
      (Function.Involutive.bijective (fun x => CharTwo.add_cancel_right x a))
    intro x
    simp only [Finset.mem_filter, hs x, hp x]
  have hcount := Finset.card_filter_add_card_filter_not (s := s) p
  exact ⟨(s.filter p).card, by change s.card = _; omega⟩

/-- Ordered colliding triples corrected for assignments using only one or two
translation pairs. Every three distinct pairs contribute 48 ordered triples. -/
def excess (m : ℕ) : ℤ := (m:ℤ) * (m-2:ℤ) * (m-4:ℤ)

private theorem small_or_ge_six {m : ℕ} (hm : Even m) :
    m = 0 ∨ m = 2 ∨ m = 4 ∨ 6 ≤ m := by
  obtain ⟨k,hk⟩ := hm
  omega

theorem excess_nonneg {m : ℕ} (hm : Even m) : 0 ≤ excess m := by
  rcases small_or_ge_six hm with rfl | rfl | rfl | h
  any_goals decide
  have h' : (6:ℤ) ≤ m := by exact_mod_cast h
  unfold excess
  exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)

theorem excess_eq_zero_iff {m : ℕ} (hm : Even m) :
    excess m = 0 ↔ m ≤ 4 := by
  rcases small_or_ge_six hm with rfl | rfl | rfl | h
  any_goals decide
  have h' : (6:ℤ) ≤ m := by exact_mod_cast h
  have hp : 0 < excess m := by
    unfold excess
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  omega

/-- Exact integer-moment criterion for the normalized or unnormalized derivative
at any nonzero increment. This applies to every exponent and field size. -/
theorem third_moment_iff (d : ℕ) (a : K) (ha : a ≠ 0) :
    (∑ b : K, (multiplicity d a b : ℤ)^3) +
      8 * (∑ b : K, (multiplicity d a b : ℤ)) =
      6 * (∑ b : K, (multiplicity d a b : ℤ)^2) ↔
      ∀ b, multiplicity d a b ≤ 4 := by
  classical
  have expansion : (∑ b : K, excess (multiplicity d a b)) =
      (∑ b : K, (multiplicity d a b : ℤ)^3) +
      8 * (∑ b : K, (multiplicity d a b : ℤ)) -
      6 * (∑ b : K, (multiplicity d a b : ℤ)^2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    unfold excess
    ring
  rw [← sub_eq_zero, ← expansion, Finset.sum_eq_zero_iff_of_nonneg]
  · simp [excess_eq_zero_iff (even_multiplicity d a _ ha)]
  · exact fun b _ => excess_nonneg (even_multiplicity d a b ha)

omit [CharP K 2] in
theorem mass (d : ℕ) (a : K) :
    (∑ b : K, multiplicity d a b) = Fintype.card K := by
  classical
  simpa [multiplicity] using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset K) (Finset.univ : Finset K)
    (fun x : K => (x+a)^d+x^d)

/-- If the uniformity bound holds, the second moment determines the exact
number of four-point output fibres. -/
theorem second_moment (d : ℕ) (a : K) (ha : a ≠ 0)
    (h : ∀ b, multiplicity d a b ≤ 4) :
    (∑ b : K, (multiplicity d a b : ℤ)^2) =
      2 * (Fintype.card K : ℤ) +
      8 * ((Finset.univ.filter (fun b : K => multiplicity d a b = 4)).card : ℤ) := by
  classical
  have hlocal (b : K) : (multiplicity d a b : ℤ)^2 =
      2*(multiplicity d a b : ℤ) + (if multiplicity d a b = 4 then 8 else 0) := by
    have hb := h b
    rcases small_or_ge_six (even_multiplicity d a b ha) with h0 | h2 | h4 | h6
    · simp [h0]
    · norm_num [h2]
    · norm_num [h4]
    · omega
  simp_rw [hlocal]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hm : (∑ b : K, (multiplicity d a b : ℤ)) = (Fintype.card K : ℤ) := by
    exact_mod_cast mass d a
  rw [hm]
  congr 1
  rw [← Finset.sum_filter]
  simp [mul_comm]

end A401119.DerivativeMoments

#print axioms A401119.DerivativeMoments.even_multiplicity
#print axioms A401119.DerivativeMoments.third_moment_iff
#print axioms A401119.DerivativeMoments.second_moment

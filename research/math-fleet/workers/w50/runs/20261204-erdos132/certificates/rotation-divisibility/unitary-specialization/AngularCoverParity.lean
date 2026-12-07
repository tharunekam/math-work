import Mathlib

namespace Erdos132.AngularCoverParity

open Finset

/-- Pairing the extensions of a valuation by the angular involution leaves an
invariant extension of odd ramification index and odd residue degree. The
weights are the factors in the usual sum of local degrees. -/
theorem invariant_odd_factors {ι : Type*} (S : Finset ι) (τ : ι → ι)
    (e f : ι → ℕ) (pres : ∀ i ∈ S, τ i ∈ S)
    (twice : ∀ i ∈ S, τ (τ i) = i)
    (ep : ∀ i ∈ S, e (τ i) = e i) (fp : ∀ i ∈ S, f (τ i) = f i)
    (total : Odd (∑ i ∈ S, e i * f i)) :
    ∃ i ∈ S, τ i = i ∧ (e i : ZMod 2) ≠ 0 ∧ (f i : ZMod 2) ≠ 0 := by
  classical
  have two : (2 : ZMod 2) = 0 := by decide
  let w (i : ι) : ZMod 2 := (e i : ZMod 2) * (f i : ZMod 2)
  have nz : (∑ i ∈ S, w i) ≠ 0 := by
    have cast_sum : (↑(∑ i ∈ S, e i * f i) : ZMod 2) = ∑ i ∈ S, w i := by
      simp [w]
    rw [← cast_sum]
    obtain ⟨k, hk⟩ := total
    rw [hk]
    simp [two]
  by_contra no
  apply nz
  apply Finset.sum_involution (fun i _ => τ i)
  · intro i hi
    have same : w (τ i) = w i := by simp only [w, ep i hi, fp i hi]
    rw [same, ← two_mul, two, zero_mul]
  · intro i hi nonzero fixed
    apply no
    refine ⟨i, hi, fixed, ?_, ?_⟩
    · intro z
      exact nonzero (by simp [w, z])
    · intro z
      exact nonzero (by simp [w, z])
  · exact pres
  · exact twice

theorem fixed_inverse_sign {K : Type*} [Field K] {g : K}
    (nz : g ≠ 0) (fixed : g = g⁻¹) : g = 1 ∨ g = -1 := by
  have prod : g*g = 1 := calc
    g*g = g*g⁻¹ := congrArg (fun a => g*a) fixed
    _ = 1 := mul_inv_cancel₀ nz
  have fac : (g-1)*(g+1) = 0 := by linear_combination prod
  rcases mul_eq_zero.mp fac with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    linear_combination h

/-- A sign-valued characteristic-zero residue cannot kill a sum of odd length.
The integer tracks both the field sum and the parity of the number of terms. -/
theorem sign_lift {K : Type*} [Field K] (L : List K)
    (sign : ∀ x ∈ L, x = 1 ∨ x = -1) :
    ∃ a : ℤ, (a : K) = L.sum ∧ (a : ZMod 2) = (L.length : ZMod 2) := by
  induction L with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha, hp⟩ := ih (fun y hy => sign y (by simp [hy]))
    have negone : (-1 : ZMod 2) = 1 := by decide
    obtain h | h := sign x (by simp)
    · refine ⟨a+1, ?_, ?_⟩
      · simp [h, ha, add_comm]
      · simp [hp]
    · refine ⟨a+(-1), ?_, ?_⟩
      · simp [h, ha, add_comm]
      · simp [hp, negone]

theorem odd_sign_sum {K : Type*} [Field K] [CharZero K] (L : List K)
    (sign : ∀ x ∈ L, x = 1 ∨ x = -1) (odd : Odd L.length) : L.sum ≠ 0 := by
  obtain ⟨a, ha, hp⟩ := sign_lift L sign
  intro zero
  have az : a = 0 := Int.cast_eq_zero.mp (ha.trans zero)
  obtain ⟨k, hk⟩ := odd
  have two : (2 : ZMod 2) = 0 := by decide
  simpa [az, hk, two] using hp

#print axioms invariant_odd_factors
#print axioms fixed_inverse_sign
#print axioms sign_lift
#print axioms odd_sign_sum

end Erdos132.AngularCoverParity

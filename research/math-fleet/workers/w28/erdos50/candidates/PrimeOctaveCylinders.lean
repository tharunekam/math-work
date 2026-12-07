import Mathlib

namespace MathFleet.W28.PrimeOctaves

open scoped BigOperators

private def cylinder (A m : Finset ℕ) : ℝ :=
  ∏ p ∈ A, if p ∈ m then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)

private def anchor (m : Finset ℕ) : ℝ :=
  ∏ p ∈ m, (1 - 1 / (p : ℝ))

private theorem insertion (A m : Finset ℕ) {q : ℕ} (hA : q ∈ A) (hm : q ∉ m)
    (hq : 1 < q) :
    cylinder A (insert q m) = cylinder A m * (1 / ((q : ℝ) - 1)) := by
  classical
  let bit (n : Finset ℕ) (p : ℕ) : ℝ :=
    if p ∈ n then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)
  have rest : (∏ p ∈ A.erase q, bit (insert q m) p) = ∏ p ∈ A.erase q, bit m p := by
    apply Finset.prod_congr rfl
    intro p hp
    have ne := (Finset.mem_erase.mp hp).1
    simp [bit, Finset.mem_insert, ne]
  change (∏ p ∈ A, bit (insert q m) p) = (∏ p ∈ A, bit m p) * _
  rw [← A.prod_erase_mul (bit (insert q m)) hA, ← A.prod_erase_mul (bit m) hA, rest]
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
  have hn : (q : ℝ) ≠ 0 := by linarith
  have hd : (q : ℝ) - 1 ≠ 0 := by linarith
  have odds : (1 / (q : ℝ)) = (1 - 1 / (q : ℝ)) * (1 / ((q : ℝ) - 1)) := by
    field_simp [hn, hd] <;> ring
  have eq0 : bit (insert q m) q = 1 / (q : ℝ) := by simp [bit]
  have eq1 : bit m q = 1 - 1 / (q : ℝ) := by simp [bit, hm]
  rw [eq0, eq1, mul_assoc]
  exact congrArg (fun y : ℝ => (∏ p ∈ A.erase q, bit m p) * y) odds

/-- The true finite Euler-mask events obtained by one additional prime are disjoint.
Their mass is the sum of the ordinary insertion odds and all their anchors
lie in an explicitly controlled interval to the left of the center. -/
theorem one_prime_octave_cylinders :
    ∀ (A m Q : Finset ℕ) (U x : ℝ), 0 < U → 0 < anchor m →
    (∀ q ∈ Q, q ∈ A ∧ q ∉ m ∧ 1 < q ∧ U ≤ 8 * (q : ℝ) ∧ 4 * (q : ℝ) ≤ U) →
    0 ≤ anchor m - x → anchor m - x ≤ 2 * (anchor m / U) →
    (∑ T ∈ Q.image (fun q => insert q m), cylinder A T) =
        cylinder A m * ∑ q ∈ Q, 1 / ((q : ℝ) - 1) ∧
    ∀ T ∈ Q.image (fun q => insert q m),
      x - 8 * (anchor m / U) ≤ anchor T ∧ anchor T ≤ x - 2 * (anchor m / U) := by
  classical
  intro A m Q U x hU hz hQ hx hx'
  constructor
  · have inj : Set.InjOn (fun q : ℕ => insert q m) (Q : Set ℕ) := by
      intro i hi j hj eq
      have mem : i ∈ insert j m := by
        rw [← eq]
        exact Finset.mem_insert_self i m
      exact (Finset.mem_insert.mp mem).resolve_right (hQ i hi).2.1
    rw [Finset.sum_image inj, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q hq => insertion A m (hQ q hq).1 (hQ q hq).2.1 (hQ q hq).2.2.1)
  · intro T hT
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨_, hm, hp, hlo, hhi⟩ := hQ q hq
    have hp' : 1 < (q : ℝ) := by exact_mod_cast hp
    have hpos : (0 : ℝ) < q := by linarith
    have massLo : 4 * (anchor m / U) ≤ anchor m / (q : ℝ) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hU hpos).2
      nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hhi)]
    have massHi : anchor m / (q : ℝ) ≤ 8 * (anchor m / U) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hpos hU).2
      nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hlo)]
    have loc : anchor (insert q m) = anchor m - anchor m / (q : ℝ) := by
      rw [anchor, Finset.prod_insert hm]
      change (1 - 1 / (q : ℝ)) * anchor m = _
      ring
    rw [loc]
    constructor <;> linarith

end MathFleet.W28.PrimeOctaves

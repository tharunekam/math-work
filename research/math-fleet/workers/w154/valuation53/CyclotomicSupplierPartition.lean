import SeedForestProducts

/-! Refine either prime-supplier tree by an arbitrary label on its roots.
The labels need not form a finite type. Only labels attained on the prime
set are used when summing the exponent or multiplying the weights. -/

namespace CyclotomicSupplierPartition

open scoped BigOperators

/-- Label an ordinary prime by following successive suppliers up to its root. -/
def label (parent : ℕ → Option ℕ) (root : ℕ → ℕ) (top q : ℕ) : ℕ :=
  match parent q with
  | none => root q
  | some p => if _h : q < p ∧ p < top then label parent root top p else root q
termination_by top - q
decreasing_by omega

theorem label_of_root (parent : ℕ → Option ℕ) (root : ℕ → ℕ) (top q : ℕ)
    (hq : parent q = none) : label parent root top q = root q := by
  rw [label]
  simp [hq]

theorem label_of_parent (parent : ℕ → Option ℕ) (root : ℕ → ℕ) (top q p : ℕ)
    (h : parent q = some p) (hr : q < p) (ht : p < top) :
    label parent root top q = label parent root top p := by
  rw [label]
  simp [h, hr, ht]

/-- Every label satisfies the exact component identity, using the global
factorization of each ordinary numerator and the product of its labeled roots. -/
theorem component_identity (P : Finset ℕ) (parent : ℕ → Option ℕ)
    (root k t : ℕ → ℕ) (top : ℕ)
    (bound : ∀ p ∈ P, p < top) (positive : ∀ p ∈ P, p ≠ 0)
    (edge : ∀ q ∈ P, ∀ p, parent q = some p → p ∈ P ∧ q < p)
    (factor : ∀ p ∈ P, (p : ℚ) + 1 =
      ((2 : ℚ) ^ k p * 53 ^ t p) *
        ∏ q ∈ P.filter (fun q => parent q = some p), (q : ℚ))
    (j : ℕ) :
    let S := P.filter (fun q => label parent root top q = j)
    (∏ q ∈ P.filter (fun q => parent q = none ∧ root q = j), (q : ℚ)) *
      (∏ p ∈ S, ((p : ℚ) + 1) / (p : ℚ)) =
        (2 : ℚ) ^ (∑ p ∈ S, k p) * 53 ^ (∑ p ∈ S, t p) := by
  classical
  let S := P.filter (fun q => label parent root top q = j)
  have inS {q : ℕ} : q ∈ S ↔ q ∈ P ∧ label parent root top q = j := Finset.mem_filter
  have same {q p : ℕ} (hq : q ∈ P) (hp : parent q = some p) :
      label parent root top q = label parent root top p := by
    obtain ⟨hP, hlt⟩ := edge q hq p hp
    exact label_of_parent parent root top q p hp hlt (bound p hP)
  have closed (q : ℕ) (hq : q ∈ S) (p : ℕ) (hp : parent q = some p) : p ∈ S := by
    obtain ⟨hqP,hj⟩ := inS.mp hq
    exact inS.mpr ⟨(edge q hqP p hp).1, (same hqP hp).symm.trans hj⟩
  have roots : P.filter (fun q => parent q = none ∧ root q = j) =
      S.filter (fun q => parent q = none) := by
    ext q
    simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨hq, hp, hj⟩
      exact ⟨⟨hq, (label_of_root parent root top q hp).trans hj⟩, hp⟩
    · rintro ⟨⟨hq, hj⟩, hp⟩
      exact ⟨hq, hp, (label_of_root parent root top q hp).symm.trans hj⟩
  have children (p : ℕ) (hp : p ∈ S) :
      P.filter (fun q => parent q = some p) = S.filter (fun q => parent q = some p) := by
    ext q
    simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨hq, he⟩
      exact ⟨⟨hq, (same hq he).trans (inS.mp hp).2⟩, he⟩
    · rintro ⟨⟨hq, _⟩, he⟩
      exact ⟨hq, he⟩
  change _ * (∏ p ∈ S, _) = _
  rw [← SeedForestProducts.collect_powers S k t (2 : ℚ) 53]
  apply SeedForestProducts.component_product S parent (fun p => (2 : ℚ) ^ k p * 53 ^ t p)
  · exact fun p hp => positive p (inS.mp hp).1
  · exact closed
  · rw [roots]
  · intro p hp
    rw [← children p hp]
    exact factor p (inS.mp hp).1

/-- Summing by labels exhausts the supply of 53; arbitrary labels and empty
fibers do not change the count. -/
theorem total_exponent (P : Finset ℕ) (c t : ℕ → ℕ) :
    (∑ j ∈ P.image c, ∑ p ∈ P.filter (fun p => c p = j), t p) = ∑ p ∈ P, t p := by
  exact Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem c hp) t

/-- Multiplication by label preserves the total ordinary-prime weight. -/
theorem total_weight (P : Finset ℕ) (c : ℕ → ℕ) (w : ℕ → ℚ) :
    (∏ j ∈ P.image c, ∏ p ∈ P.filter (fun p => c p = j), w p) = ∏ p ∈ P, w p := by
  exact Finset.prod_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem c hp) w

/-- Product capacity pays for the sum of all individual excesses over one. -/
theorem sum_excess_le (I : Finset ℕ) (w : ℕ → ℚ) (one : ∀ i ∈ I, 1 ≤ w i) :
    (∑ i ∈ I, (w i - 1)) ≤ (∏ i ∈ I, w i) - 1 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have wa := one a (Finset.mem_insert_self a I)
    have rest : ∀ i ∈ I, 1 ≤ w i := fun i hi => one i (Finset.mem_insert_of_mem hi)
    have bound := ih rest
    have pos : 0 ≤ ∑ i ∈ I, (w i - 1) := Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (rest i hi))
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg (sub_nonneg.mpr wa) (show 0 ≤ (∏ i ∈ I, w i) - 1 by linarith)]

/-- Combine an exponent budget and the rational excess budget. Each pointwise
charge can be obtained from a certified dyadic window for that label. -/
theorem joint_capacity (I : Finset ℕ) (w t g : ℕ → ℚ) (A S E U : ℚ)
    (hA : 0 ≤ A) (hS : 0 ≤ S) (one : ∀ i ∈ I, 1 ≤ w i)
    (cost : ∀ i ∈ I, g i ≤ S * (w i - 1))
    (texp : (∑ i ∈ I, t i) ≤ E) (room : (∏ i ∈ I, w i) < U) :
    (∑ i ∈ I, (A * t i + g i)) ≤ A * E + S * (U - 1) := by
  have gaps := Finset.sum_le_sum cost
  rw [← Finset.mul_sum] at gaps
  have slack := (sum_excess_le I w one).trans (sub_le_sub_right room.le 1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left texp hA)
    (gaps.trans (mul_le_mul_of_nonneg_left slack hS))

end CyclotomicSupplierPartition

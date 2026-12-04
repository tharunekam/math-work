import Mathlib

open scoped BigOperators

namespace FleetFiniteExclusions

def forbiddenFactors : Finset ℕ :=
  {5, 7, 11, 13, 17, 19, 23, 29, 41, 43, 53, 59, 67, 71, 83, 139, 157, 199}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem forbiddenFactors_spec :
    ∀ q ∈ forbiddenFactors,
      Nat.Prime q ∧ q ≤ 199 ∧ q ≠ 127 ∧ ¬ q ∣ 2 ∧ ¬ q ∣ 1062153 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem bounded_candidate_table :
    ∀ r : Fin 414, Nat.Prime r.val → 199 ≤ r.val →
      r.val = 281 ∨ r.val = 383 ∨ ∃ q ∈ forbiddenFactors, q ∣ r.val + 1 := by
  decide

theorem prime_dvd_product_iff (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ) :
    q ∣ ∏ r ∈ R, r ↔ ∃ r ∈ R, q ∣ r := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | @insert a R ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp only [Finset.mem_insert]
    constructor
    · rintro (h | ⟨r, hr, h⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨r, Or.inr hr, h⟩
    · rintro ⟨r, hr, h⟩
      rcases hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ⟨r, hr, h⟩

theorem prime_dvd_product_mem (q : ℕ) (hq : Nat.Prime q) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r) (hdiv : q ∣ ∏ r ∈ R, r) : q ∈ R := by
  obtain ⟨r, hr, hqr⟩ := (prime_dvd_product_iff q hq R).mp hdiv
  rcases (hR r hr).eq_one_or_self_of_dvd hqr with hqone | hqeq
  · exact (hq.ne_one hqone).elim
  · simpa [hqeq] using hr

theorem prime_factor_succ_mem (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r q : ℕ} (hr : r ∈ R) (hq : Nat.Prime q)
    (hq2 : ¬ q ∣ 2) (hqC : ¬ q ∣ 1062153) (hqr : q ∣ r + 1) : q ∈ R := by
  have hdprod : q ∣ ∏ s ∈ R, (s + 1) :=
    hqr.trans (Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hr)
  have hdleft : q ∣ (2 ^ p + 1) * (∏ s ∈ R, (s + 1)) :=
    dvd_mul_of_dvd_right hdprod _
  rw [heq] at hdleft
  rcases hq.dvd_mul.mp hdleft with hdc | hdR
  · rcases hq.dvd_mul.mp hdc with hd2 | hdC
    · exact (hq2 (hq.dvd_of_dvd_pow hd2)).elim
    · exact (hqC hdC).elim
  · exact prime_dvd_product_mem q hq R hR hdR

theorem no_199 (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r)) : 199 ∉ R := by
  intro h199
  have h5 : 5 ∈ R := prime_factor_succ_mem p R hR heq h199
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have := hlow 5 h5 (by norm_num)
  omega

theorem small_member_candidates (p : ℕ) (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r)
    (hlow : ∀ r ∈ R, r ≠ 127 → 199 ≤ r)
    (heq : (2 ^ p + 1) * (∏ r ∈ R, (r + 1)) =
      2 ^ (p - 20) * 1062153 * (∏ r ∈ R, r))
    {r : ℕ} (hr : r ∈ R) (hr127 : r ≠ 127) (hr414 : r < 414) :
    r = 281 ∨ r = 383 := by
  have ht := bounded_candidate_table ⟨r, hr414⟩ (hR r hr) (hlow r hr hr127)
  rcases ht with h281 | h383 | ⟨q, hq, hqr⟩
  · exact Or.inl h281
  · exact Or.inr h383
  · obtain ⟨hqp, hqle, hq127, hq2, hqC⟩ := forbiddenFactors_spec q hq
    have hqm := prime_factor_succ_mem p R hR heq hr hqp hq2 hqC hqr
    have hqge := hlow q hqm hq127
    have hqeq : q = 199 := by omega
    subst q
    exact (no_199 p R hR hlow heq hqm).elim

end FleetFiniteExclusions

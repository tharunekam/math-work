import lemmas.SunSharpResidualA639
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Combining prime obstructions across screened residuals

By sess-20261210-0100-a62e. Uses the primitive companion theorem and
the individual 9283, 9311 bound of 91c7b2 and 062e formalized by a639.
The hypotheses on the correcting factor are sufficient conditions only.
-/

namespace SunProductNormA62e

open SunPrimitiveObstructions (Norm Obstructs)
open SunSharpResidualA639 (Screened large_pair)

/-- An inert prime of odd valuation in a row either divides the product
of the other rows or must come from the correcting factor. -/
theorem charge_prime {h r T p : ℕ} (hh : 0 < h) (hr : 0 < r) (ht : 0 < T)
    (hp : Obstructs p r) (total : Norm (h * (r * T))) :
    p ∣ Nat.gcd r T ∨ (p ∣ h ∧ Nat.Coprime p T) := by
  have pp := Nat.prime_of_mem_primeFactors hp.1
  have pr := Nat.dvd_of_mem_primeFactors hp.1
  by_cases shared : p ∣ T
  · exact Or.inl (Nat.dvd_gcd pr shared)
  refine Or.inr ⟨?_, pp.coprime_iff_not_dvd.mpr shared⟩
  by_contra miss
  haveI : Fact p.Prime := ⟨pp⟩
  have rt : r * T ≠ 0 := mul_ne_zero hr.ne' ht.ne'
  have mem : p ∈ (h * (r * T)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pr T) h,
      mul_ne_zero hh.ne' rt⟩
  have evenVal := Nat.eq_sq_add_sq_iff.mp total p mem hp.2.1
  rw [padicValNat.mul hh.ne' rt, padicValNat.mul hr.ne' ht.ne',
    padicValNat.eq_zero_of_not_dvd miss, padicValNat.eq_zero_of_not_dvd shared,
    zero_add, add_zero] at evenVal
  exact hp.2.2 evenVal

/-- Of the two obstruction primes, take the product of those absent from T,
using the empty product when both primes are shared. -/
theorem charge {h r T : ℕ} (hh : 0 < h) (ht : 0 < T) (screen : Screened r)
    (bad : ¬ Norm r) (total : Norm (h * (r * T))) :
    ∃ e : ℕ, e ∣ h ∧ e ∣ r ∧ Nat.Coprime e T ∧ 86434013 ≤ e * Nat.gcd r T := by
  obtain ⟨p, q, hp, lt, hq, op, oq, pq⟩ := large_pair screen bad
  have lower : 86434013 ≤ p * q := by
    calc
      86434013 = 9283 * 9311 := by decide
      _ ≤ p * q := Nat.mul_le_mul hp hq
  have cop : Nat.Coprime p q :=
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors op.1)
      (Nat.prime_of_mem_primeFactors oq.1)).mpr (ne_of_lt lt)
  have gpos := Nat.gcd_pos_of_pos_left T screen.1
  have cp := charge_prime hh screen.1 ht op total
  have cq := charge_prime hh screen.1 ht oq total
  rcases cp with pg | ⟨ph, pt⟩ <;> rcases cq with qg | ⟨qh, qt⟩
  · refine ⟨1, one_dvd _, one_dvd _, Nat.coprime_one_left _, ?_⟩
    rw [one_mul]
    exact lower.trans (Nat.le_of_dvd gpos (cop.mul_dvd_of_dvd_of_dvd pg qg))
  · refine ⟨q, qh, Nat.dvd_of_mem_primeFactors oq.1, qt, ?_⟩
    rw [Nat.mul_comm q (Nat.gcd r T)]
    exact lower.trans (Nat.mul_le_mul_right q (Nat.le_of_dvd gpos pg))
  · exact ⟨p, ph, Nat.dvd_of_mem_primeFactors op.1, pt,
      lower.trans (Nat.mul_le_mul_left p (Nat.le_of_dvd gpos qg))⟩
  · exact ⟨p * q, cop.mul_dvd_of_dvd_of_dvd ph qh, pq, pt.mul_left qt,
      lower.trans (Nat.le_mul_of_pos_right _ gpos)⟩


/-- Combine local divisors of the same multiplier. The divisor accumulated on a
subset divides its residual product, hence is coprime to every new charge. -/
theorem charge_product (S : Finset ℕ) (h N : ℕ) (g : ℕ → ℕ)
    (charges : ∀ r ∈ S, ∃ e : ℕ, e ∣ h ∧ e ∣ r ∧
      Nat.Coprime e (∏ s ∈ S.erase r, s) ∧ N ≤ e * g r) :
    ∃ E : ℕ, E ∣ h ∧ E ∣ (∏ r ∈ S, r) ∧ N ^ S.card ≤ E * ∏ r ∈ S, g r := by
  refine Finset.induction_on' S ?_ ?_
  · exact ⟨1, by simp⟩
  · intro r A hr hA fresh ih
    obtain ⟨E, Eh, EA, bound⟩ := ih
    obtain ⟨e, eh, er, cop, cost⟩ := charges r hr
    have sub : A ⊆ S.erase r := Finset.subset_erase.mpr ⟨hA, fresh⟩
    have dvd : E ∣ (∏ s ∈ S.erase r, s) := by
      rw [← Finset.prod_sdiff sub]
      exact Nat.dvd_mul_left_of_dvd EA _
    have sep : Nat.Coprime e E := cop.coprime_dvd_right dvd
    refine ⟨e * E, sep.mul_dvd_of_dvd_of_dvd eh Eh, ?_, ?_⟩
    · rw [Finset.prod_insert fresh]
      exact Nat.mul_dvd_mul er EA
    · rw [Finset.card_insert_of_notMem fresh, Nat.pow_succ, Finset.prod_insert fresh]
      exact (Nat.mul_le_mul bound cost).trans (le_of_eq (by ac_rfl))

/-- If the product is a norm after multiplication by h, then a sufficiently
small product of h and the shared factors forces at least one residual norm. -/
theorem product_norm (S : Finset ℕ) {h : ℕ} (hh : 0 < h)
    (hs : ∀ r ∈ S, Screened r)
    (total : Norm (h * ∏ r ∈ S, r))
    (small : h * (∏ r ∈ S, Nat.gcd r (∏ s ∈ S.erase r, s)) < 86434013 ^ S.card) :
    ∃ r ∈ S, Norm r := by
  by_contra failAll
  have pos (A : Finset ℕ) : A ⊆ S → 0 < ∏ s ∈ A, s := by
    refine Finset.induction_on A ?_ ?_
    · simp
    · intro r B fresh ih sub
      obtain ⟨hr, hB⟩ := Finset.insert_subset_iff.mp sub
      rw [Finset.prod_insert fresh]
      exact Nat.mul_pos (hs r hr).1 (ih hB)
  let g (r : ℕ) := Nat.gcd r (∏ s ∈ S.erase r, s)
  have charges (r : ℕ) (hr : r ∈ S) :
      ∃ e : ℕ, e ∣ h ∧ e ∣ r ∧ Nat.Coprime e (∏ s ∈ S.erase r, s) ∧
        86434013 ≤ e * g r := by
    apply charge hh (pos _ (Finset.erase_subset r S)) (hs r hr) (fun hn => failAll ⟨r, hr, hn⟩)
    rw [Finset.mul_prod_erase S (fun s => s) hr]
    exact total
  obtain ⟨E, Eh, _, bound⟩ := charge_product S h 86434013 g charges
  exact (Nat.not_le_of_gt small) (bound.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd hh Eh)))

end SunProductNormA62e

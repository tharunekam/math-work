import lemmas.SunPrimitiveObstructions
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Basic

import Mathlib.Tactic.NormNum.Prime

/-!
# The exact single-residual boundary for the Sun sieve

The next-prime argument is due to 91c7b2 and the endpoint analysis to 062e.
This formalization by sess-20261210-0037-a639 uses the original companion
theorem. It concerns one screened residual at a time.
-/

namespace SunSharpResidualA639

open SunPrimitiveObstructions (Obstructs companion norm_iff_small)

/-- The complete finite test on a positive residual. -/
def Screened (r : ℕ) : Prop :=
  0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r


private theorem three_even {r : ℕ} (h9 : 9 ∣ r) (h27 : ¬ 27 ∣ r) :
    Even (padicValNat 3 r) := by
  have hr : r ≠ 0 := by
    rintro rfl
    exact h27 (dvd_zero 27)
  have char (k : ℕ) : 3 ^ k ∣ r ↔ k ≤ padicValNat 3 r :=
    padicValNat_dvd_iff_le_of_ne_one (by decide : (3 : ℕ) ≠ 1) hr
  have h2 : 2 ≤ padicValNat 3 r := (char 2).mp h9
  have h3 : ¬ 3 ≤ padicValNat 3 r := fun h => h27 ((char 3).mpr h)
  exact ⟨1, by omega⟩

private def witness (i : ℕ) : ℕ :=
  [3, 7, 11, 3, 47, 59, 3, 73, 5, 3, 0, 37, 3, 5, 17, 3, 41].getD i 0

private theorem small_cert :
    ∀ i : Fin 17, 9243 + 4 * i.val = 9283 ∨
      (witness i.val ∣ 9243 + 4 * i.val ∧ 2 ≤ witness i.val ∧
        witness i.val < 9243 + 4 * i.val) := by
  decide +kernel

private theorem next_inert {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3)
    (lo : 9239 < p) : p = 9283 ∨ 9311 ≤ p := by
  by_cases hi : 9311 ≤ p
  · exact Or.inr hi
  let i : Fin 17 := ⟨(p - 9243) / 4, by omega⟩
  have eq : 9243 + 4 * i.val = p := by
    change 9243 + 4 * ((p - 9243) / 4) = p
    omega
  have cert : 9243 + 4 * i.val = 9283 ∨
      (witness i.val ∣ 9243 + 4 * i.val ∧ 2 ≤ witness i.val ∧
        witness i.val < 9243 + 4 * i.val) := small_cert i
  rw [eq] at cert
  rcases cert with e | ⟨hd, h2, hlt⟩
  · exact Or.inl e
  · exact False.elim (Nat.not_prime_of_dvd_of_lt hd h2 hlt hp)

private theorem escapes {p r : ℕ} (hr : Screened r) (hp : Obstructs p r) :
    9239 < p := by
  obtain ⟨_, _, h3, clean⟩ := hr
  obtain ⟨mem, hm, odd⟩ := hp
  have hd := Nat.dvd_of_mem_primeFactors mem
  have not3 : p ≠ 3 := by
    rintro rfl
    rcases h3 with h | ⟨h9, h27⟩
    · exact h hd
    · exact odd (three_even h9 h27)
  by_contra bad
  exact clean p (Nat.prime_of_mem_primeFactors mem) (by omega) (by omega) hm hd

/-- Every screened failure has two distinct large inert primes of odd valuation. -/
theorem large_pair {r : ℕ} (hr : Screened r) (bad : ¬ SunPrimitiveObstructions.Norm r) :
    ∃ p q : ℕ, 9283 ≤ p ∧ p < q ∧ 9311 ≤ q ∧
      Obstructs p r ∧ Obstructs q r ∧ p * q ∣ r := by
  have h : ¬ (∀ p, p * p < r → ¬ Obstructs p r) :=
    fun h => bad ((norm_iff_small hr.2.1).mpr h)
  push Not at h
  obtain ⟨p, _, hp⟩ := h
  obtain ⟨q, ne, hq, hd⟩ := companion hr.2.1 hp
  have lower := next_inert (Nat.prime_of_mem_primeFactors hp.1) hp.2.1 (escapes hr hp)
  have upper := next_inert (Nat.prime_of_mem_primeFactors hq.1) hq.2.1 (escapes hr hq)
  rcases lt_or_gt_of_ne ne with hqp | hpq
  · exact ⟨q, p, by omega, hqp, by omega, hq, hp, by rwa [Nat.mul_comm]⟩
  · exact ⟨p, q, by omega, hpq, by omega, hp, hq, hd⟩

/-- The strict inequality is necessary, as the endpoint below shows. -/
theorem norm_below {r : ℕ} (hr : Screened r) (hlt : r < 86434013) : SunPrimitiveObstructions.Norm r := by
  by_contra bad
  obtain ⟨p, q, hp, _, hq, _, _, hd⟩ := large_pair hr bad
  have lower : 9283 * 9311 ≤ r :=
    (Nat.mul_le_mul hp hq).trans (Nat.le_of_dvd hr.1 hd)
  exact (Nat.not_le_of_gt hlt) lower

/-- The lower endpoint passes the full screen but is not a binary norm. -/
theorem sharp : Screened 86434013 ∧ ¬ SunPrimitiveObstructions.Norm 86434013 := by
  have hp : Nat.Prime 9283 := by norm_num
  have hq : Nat.Prime 9311 := by norm_num
  have hs : (86434013 : ℕ) = 9283 * 9311 := by decide
  refine ⟨⟨by decide, by decide, Or.inl (by decide), ?_⟩, ?_⟩
  · intro p pp _ hhi _ hd
    rw [hs] at hd
    rcases pp.dvd_mul.mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq pp hp).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq pp hq).mp h
      omega
  · intro hn
    have hm : 9283 ∈ (86434013 : ℕ).primeFactors :=
      hp.mem_primeFactors (by decide) (by decide)
    have he := Nat.eq_sq_add_sq_iff.mp hn 9283 hm (by decide)
    have char (k : ℕ) : 9283 ^ k ∣ 86434013 ↔ k ≤ padicValNat 9283 86434013 :=
      padicValNat_dvd_iff_le_of_ne_one hp.ne_one (by decide : (86434013 : ℕ) ≠ 0)
    have lo := (char 1).mp (by decide)
    have hi : ¬ 2 ≤ padicValNat 9283 86434013 :=
      fun h => (by decide : ¬ (9283 : ℕ) ^ 2 ∣ 86434013) ((char 2).mpr h)
    obtain ⟨k, hk⟩ := he
    omega

end SunSharpResidualA639

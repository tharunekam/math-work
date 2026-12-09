import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-! Prime support restrictions from the outer identity in the preserved
stripping set T of the Erdős 1052 R4 branch. -/

namespace ResidualOuterSupport6070

/-- A missing odd prime other than q cannot divide any successor in T. -/
theorem no_successor {q j k B r : ℕ} (T : Finset ℕ) (hq : q.Prime) (hr : r.Prime)
    (neTwo : r ≠ 2) (neQ : r ≠ q) (miss : r ∉ T) (pr : ∀ p ∈ T, p.Prime)
    (bal : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^B*q^k*∏ p ∈ T, p) :
    ∀ p ∈ T, ¬r ∣ 1+p := by
  intro p mem dvd
  have h₁ := dvd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => 1+x) mem)
  have h₂ := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₁ (1+q^k)) (q^j)
  rw [bal] at h₂
  have cq := (Nat.coprime_primes hr hq).mpr neQ
  have ct := (Nat.coprime_primes hr Nat.prime_two).mpr neTwo
  have div := ((ct.pow_right B).mul_right (cq.pow_right k)).dvd_of_dvd_mul_left h₂
  obtain ⟨v, hv, hrv⟩ := (hr.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp div
  exact miss (((pr v hv).dvd_iff_eq hr.ne_one).mp hrv ▸ hv)

/-- Missing 3 rules out every prime 2 modulo 3 among the preserved support.
Missing 5 then rules out 19 by its successor 20. -/
theorem outer_residues {q j k B : ℕ} (T : Finset ℕ) (hq : q.Prime)
    (q3 : 3 ≠ q) (q5 : 5 ≠ q) (three : 3 ∉ T) (pr : ∀ p ∈ T, p.Prime)
    (bal : q^j*((1+q^k)*∏ p ∈ T, (1+p)) = 2^B*q^k*∏ p ∈ T, p) :
    ∀ p ∈ T, p ≠ 3 ∧ p ≠ 19 ∧ p % 3 ≠ 2 := by
  have threeFree := no_successor (r:=3) T hq Nat.prime_three (by decide) q3 three pr bal
  have five : 5 ∉ T := fun h => threeFree 5 h (by decide)
  have fiveFree := no_successor (r:=5) T hq (by decide) (by decide) q5 five pr bal
  have nineteen : 19 ∉ T := fun h => fiveFree 19 h (by decide)
  intro p hp
  refine ⟨fun e => three (e ▸ hp), fun e => nineteen (e ▸ hp), ?_⟩
  intro m
  exact threeFree p hp (by omega)

/-- For q = 683 the only preserved primes below 31 are 7 and 13. -/
theorem exceptional_683_support {j k B : ℕ} (T : Finset ℕ) (three : 3 ∉ T)
    (pr : ∀ p ∈ T, p.Prime)
    (bal : 683^j*((1+683^k)*∏ p ∈ T, (1+p)) = 2^B*683^k*∏ p ∈ T, p) :
    ∀ p ∈ T, p=7 ∨ p=13 ∨ 31≤p := by
  have h := outer_residues T (by norm_num1) (by decide) (by decide) three pr bal
  have checked : ∀ n : Fin 31, n.val.Prime → n.val ≠ 3 → n.val ≠ 19 →
      n.val % 3 ≠ 2 → n.val = 7 ∨ n.val = 13 := by decide
  intro p hp
  by_cases large : 31 ≤ p
  · exact Or.inr (Or.inr large)
  obtain ⟨p3,p19,mod⟩ := h p hp
  rcases checked ⟨p,by omega⟩ (pr p hp) p3 p19 mod with seven | thirteen
  · exact Or.inl seven
  · exact Or.inr (Or.inl thirteen)

end ResidualOuterSupport6070

import ResidualPrimeFrontier523

/-! All prime factors of an admissible odd exponent are 7, 13, 19 or at least 523. -/

namespace ResidualOddChains6070

theorem all_prime_factors_523 {a q j b : ℕ} (S : Finset ℕ) (ha : Odd a)
    (hq : q.Prime) (avoid : ¬q ∣ 2^a+1) (pr : ∀ p ∈ S, p.Prime)
    (supply : 2^a+1 ∣ ∏ p ∈ S, p)
    (bal : (2^a+1)*(∏ p ∈ S, (1+p)) = 2^b*q^j*(∏ p ∈ S, p)) {p : ℕ} (hp : p.Prime) (hd : p ∣ a) :
    p=7 ∨ p=13 ∨ p=19 ∨ (523 ≤ p ∧ p%6=1) := by
  have res := ResidualOddExponentSieve6070.divisor_one_mod_six S ha hq avoid pr supply bal p hd
  by_cases low : p ≤ 127
  · rcases sharp_divisors_through_127 S ha hq avoid pr supply bal hd low with h | h | h | h
    · exact (hp.ne_one h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  refine Or.inr (Or.inr (Or.inr ⟨?_,res⟩))
  by_contra! bad
  have lb : 128 ≤ p := by omega
  have e139 : p ≠ 139 := by rintro rfl; exact index_139_excluded S ha hq avoid pr supply bal hd
  have e151 : p ≠ 151 := by rintro rfl; exact index_151_excluded S ha hq avoid pr supply bal hd
  have e157 : p ≠ 157 := by rintro rfl; exact index_157_excluded S ha hq avoid pr supply bal hd
  have e163 : p ≠ 163 := by rintro rfl; exact index_163_excluded S ha hq avoid pr supply bal hd
  have e181 : p ≠ 181 := by rintro rfl; exact index_181_excluded S ha hq avoid pr supply bal hd
  have e193 : p ≠ 193 := by rintro rfl; exact index_193_excluded S ha hq avoid pr supply bal hd
  have e199 : p ≠ 199 := by rintro rfl; exact index_199_excluded S ha hq avoid pr supply bal hd
  have e277 : p ≠ 277 := by rintro rfl; exact index_277_excluded S ha hq avoid pr supply bal hd
  have e313 : p ≠ 313 := by rintro rfl; exact index_313_excluded S ha hq avoid pr supply bal hd
  have e433 : p ≠ 433 := by rintro rfl; exact index_433_excluded S ha hq avoid pr supply bal hd
  have e457 : p ≠ 457 := by rintro rfl; exact index_457_excluded S ha hq avoid pr supply bal hd
  have nonzero (m : ℕ) (hm : m ≠ 1) (hle : m < p) : p%m ≠ 0 := by
    intro zero
    have eq := (hp.dvd_iff_eq hm).mp (Nat.dvd_of_mod_eq_zero zero)
    omega
  have r5 : p%5 ≠ 0 := nonzero 5 (by decide) (by omega)
  have r7 : p%7 ≠ 0 := nonzero 7 (by decide) (by omega)
  have r11 : p%11 ≠ 0 := nonzero 11 (by decide) (by omega)
  have r13 : p%13 ≠ 0 := nonzero 13 (by decide) (by omega)
  have r17 : p%17 ≠ 0 := nonzero 17 (by decide) (by omega)
  have r19 : p%19 ≠ 0 := nonzero 19 (by decide) (by omega)
  have r23 : p%23 ≠ 0 := nonzero 23 (by decide) (by omega)
  let keep (n : ℕ) : Bool := decide (128 ≤ n) && (n%6 == 1) &&
    (n%5 != 0) && (n%7 != 0) && (n%11 != 0) && (n%13 != 0) && (n%17 != 0) && (n%19 != 0) && (n%23 != 0) &&
    (n != 139) && (n != 151) && (n != 157) && (n != 163) && (n != 181) && (n != 193) &&
    (n != 199) && (n != 277) && (n != 313) && (n != 433) && (n != 457)
  have table : (List.range 523).filter keep = [211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499] := by decide +kernel
  have yes : keep p = true := by simp [keep,lb,res,r5, r7, r11, r13, r17, r19, r23, e139, e151, e157, e163, e181, e193, e199, e277, e313, e433, e457]
  have mem := List.mem_filter.mpr (show p ∈ List.range 523 ∧ keep p = true from ⟨List.mem_range.mpr bad,yes⟩)
  rw [table] at mem
  exact direct_indices_through_499 S ha hq avoid pr supply bal mem hd

end ResidualOddChains6070

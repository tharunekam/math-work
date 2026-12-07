import W9061584.Evaluator
import W9061584.RangeProof

namespace W9061584.Search

/-- Recover a table index from the existence proved by the factorial certificate. -/
def seek (q : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | f+1, i => if primeAt i = q then i else seek q f (i+1)

def locate (q : ℕ) : ℕ := seek q 901 0

theorem seek_hit {q j : ℕ} (h : primeAt j = q) (fuel i : ℕ) (hl : i ≤ j)
    (hu : j < i + fuel) : seek q fuel i < i+fuel ∧ primeAt (seek q fuel i) = q := by
  induction fuel generalizing i with
  | zero => omega
  | succ f ih =>
    by_cases he : primeAt i = q
    · rw [seek, if_pos he]
      exact ⟨by omega,he⟩
    · have ne : i ≠ j := by
        intro hij
        subst i
        exact he h
      have ht := ih (i+1) (by omega) (by omega)
      rw [seek, if_neg he]
      exact ⟨by omega,ht.2⟩

def smallPrimorial : ℕ := 267064515689275851355624017992790

set_option maxRecDepth 4096 in
private theorem small_divides : ∀ p : Fin 84, p.val.Prime → p.val ∣ smallPrimorial := by
  decide +kernel

def primeScreen (p : ℕ) : Bool :=
  if p ≤ 83 then decide p.Prime else decide (p ≤ 7001 ∧ Nat.gcd p smallPrimorial = 1)

theorem primeScreen_sound {p : ℕ} (h : primeScreen p = true) : p.Prime := by
  by_cases hs : p ≤ 83
  · simpa [primeScreen,hs] using h
  have pair : p ≤ 7001 ∧ Nat.gcd p smallPrimorial = 1 := by simpa [primeScreen,hs] using h
  by_contra bad
  have hn := Nat.minFac_sq_le_self (show 0 < p by omega) bad
  have hc : p.minFac ≤ 83 := by
    by_contra! ht
    have hbig := (Nat.pow_le_pow_left (show 84 ≤ p.minFac by omega) 2).trans hn
    norm_num at hbig
    omega
  have hprime := Nat.minFac_prime (show p ≠ 1 by omega)
  have hfac := small_divides ⟨p.minFac, by omega⟩ hprime
  have h1 : p.minFac ∣ Nat.gcd p smallPrimorial := Nat.dvd_gcd (Nat.minFac_dvd p) hfac
  rw [pair.2] at h1
  exact hprime.not_dvd_one h1

def entryOK (i : ℕ) : Bool :=
  if i < 901 then decide (primeScreen (primeAt i) = true ∧ (i+1 < 901 → primeAt i < primeAt (i+1))) else true

def tableRange (f : ℕ → Bool) (base width : ℕ) : Bool :=
  (List.range width).all fun j => f (base+j)

theorem tableRange_hit {f : ℕ → Bool} {base width j : ℕ} (h : tableRange f base width = true)
    (hj : j < width) : f (base+j) = true :=
  List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem span_of_tableRange {f : ℕ → Bool} {a w : ℕ} (h : tableRange f a w = true) :
    checkedSpan f a (a+w) := by
  intro i hl hh
  have hm := tableRange_hit (j := i-a) h (by omega)
  have eq : a+(i-a) = i := by omega
  simpa only [eq] using hm

end W9061584.Search

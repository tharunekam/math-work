prelude
import Init.Data.Nat.Lemmas
import Init.Data.Fin.Lemmas
import Init.Omega

namespace OeisA67599Research.Powerful

/-- Appending a block of value t and place width w gives a strict upper bound. -/
theorem decimal_block_interval (c w t : Nat) (ht : t < w) :
    c*w ≤ c*w+t ∧ c*w+t < (c+1)*w := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- An even-exponent suffix has a square product and must lie in this interval. -/
theorem square_suffix_interval {f s c w t : Nat} (ht : t < w)
    (he : f*(s*s) = c*w+t) : c*w ≤ f*(s*s) ∧ f*(s*s) < (c+1)*w := by
  rw [he]
  exact decimal_block_interval c w t ht

/-- Consecutive square endpoints certify that the whole decimal interval is empty. -/
theorem square_suffix_gap {f c w k : Nat} (hl : f*(k*k) < c*w)
    (hr : (c+1)*w ≤ f*((k+1)*(k+1))) :
    ∀ s : Nat, ¬(c*w ≤ f*(s*s) ∧ f*(s*s) < (c+1)*w) := by
  intro s hs
  by_cases hk : s ≤ k
  · have h := Nat.mul_le_mul_left f (Nat.mul_le_mul hk hk)
    omega
  · have hk' : k+1 ≤ s := by omega
    have h := Nat.mul_le_mul_left f (Nat.mul_le_mul hk' hk')
    omega

private def allBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => allBelow test k && test k

private theorem allBelow_sound (test : Nat → Bool) :
    ∀ k i, allBelow test k = true → i < k → test i = true
  | 0, _, _, hi => by omega
  | k+1, i, h, hi => by
    cases hk : allBelow test k with
    | false => simp [allBelow, hk] at h
    | true =>
      by_cases he : i = k
      · subst i
        simpa [allBelow, hk] using h
      · exact allBelow_sound test k i hk (by omega)

/-- All possible one-prime even powerful inputs in the global exponent bound. -/
theorem leading_two_ne (e : Fin 27) (he : 2 ≤ e.val) :
    2^e.val ≠ 2*(if e.val<10 then 10 else 100)+e.val := by
  let check := fun x : Nat => decide (2 ≤ x → 2^x ≠ 2*(if x<10 then 10 else 100)+x)
  have h := allBelow_sound check 27 e.val (by decide +kernel) e.isLt
  exact (of_decide_eq_true h) he

theorem leading_two_gain (e : Fin 27) (he : 2 ≤ e.val) :
    4*(2*(if e.val<10 then 10 else 100)+e.val+1) ≤ 23*2^e.val := by
  let check := fun x : Nat => decide (2 ≤ x →
    4*(2*(if x<10 then 10 else 100)+x+1) ≤ 23*2^x)
  have h := allBelow_sound check 27 e.val (by decide +kernel) e.isLt
  exact (of_decide_eq_true h) he

theorem leading_three_gain (e : Fin 18) (he : 2 ≤ e.val) :
    9*(3*(if e.val<10 then 10 else 100)+e.val+1) ≤ 33*3^e.val := by
  let check := fun x : Nat => decide (2 ≤ x →
    9*(3*(if x<10 then 10 else 100)+x+1) ≤ 33*3^x)
  have h := allBelow_sound check 18 e.val (by decide +kernel) e.isLt
  exact (of_decide_eq_true h) he

/-- Numerical seeds of the odd terminal and even large-factor estimates. -/
theorem gain_cutoffs :
    3^14 * 25 * 402245102011858274169 > 16 * 10^27 ∧
    3^13 * 25 * 402245102011858274169 > 10 * 10^27 ∧
    57^4 * 25 * 402245102011858274169 > 100 * 10^27 ∧
    435^3 * 10000 * 402245102011858274169 > 330000 * 10^27 ∧
    36^5 * 402245102011858274169 > 23 * 10^27 ∧
    15000000 * 4 * 402245102011858274169 > 23 * 10^27 ∧
    150000 < 37^4 := by decide +kernel

end OeisA67599Research.Powerful

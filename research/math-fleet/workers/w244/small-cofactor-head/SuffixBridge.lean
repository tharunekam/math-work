prelude
import Init.Omega
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Dvd
import Init.Data.Nat.MinMax
import Init.Data.Nat.Lemmas

namespace A093811.SmallCofactor

/-- Largest digit product in the first `length` two-digit residues whose
product with `q` has final two digits `r`. Leading zeros in a suffix count. -/
def residueMaximum (r q : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => max (residueMaximum r q a)
      (if q*a % 100 = r then a%10*(a/10) else 0)

theorem suffix_le_maximum {r q a : Nat} (length : Nat) (h : a < length)
    (e : q*a%100 = r) : a%10*(a/10) ≤ residueMaximum r q length := by
  induction length with
  | zero => omega
  | succ length ih =>
    by_cases endpt : a = length
    · subst a
      simp only [residueMaximum, e, if_true]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private theorem modulo_two_digits (d : Nat) : d%100%10 = d%10 ∧ d%100/10 = d/10%10 := by
  omega

private theorem hundreds_positive (d : Nat) (h : 100≤d) : 0<d ∧ 0<d/10 := by omega

/-- A mandatory two-digit suffix and a common upper prefix can be used
simultaneously when bounding a complementary divisor's digit product. -/
theorem quotient_prefix_suffix (w : Nat → Nat)
    (step : ∀ d, 0 < d → w d = d%10*w (d/10))
    (prefixBound : ∀ t d, w d ≤ 9^t * w (d/10^t))
    (n q t : Nat) (hq : q ∣ n) (hd : 100 ≤ n/q) :
    w (n/q) ≤ residueMaximum (n%100) (q%100) 100 *
      9^t * w ((n/10^(t+2))/q) := by
  let d := n/q
  have e : q*d = n := Nat.mul_div_cancel' hq
  obtain ⟨pos,pos'⟩ := hundreds_positive d hd
  have congr : (q%100) * (d%100) %100 = n%100 := by
    rw [← Nat.mul_mod, e]
  have low := suffix_le_maximum 100 (Nat.mod_lt d (by decide : 0<100)) congr
  obtain ⟨ha,hb⟩ := modulo_two_digits d
  rw [ha, hb] at low
  have idx : (d/10/10)/10^t = (n/10^(t+2))/q := by
    dsimp [d]
    simp only [Nat.div_div_eq_div_mul, Nat.pow_add]
    congr 1
    change q * 10 * 10 * 10^t = 10^t * (10*10) * q
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  change w d ≤ _
  calc
    w d = (d%10 * (d/10%10)) * w (d/10/10) := by
      rw [step d pos, step (d/10) pos', Nat.mul_assoc]
    _ ≤ residueMaximum (n%100) (q%100) 100 *
        (9^t * w ((d/10/10)/10^t)) := Nat.mul_le_mul low (prefixBound t _)
    _ = _ := by rw [idx, Nat.mul_assoc]

#print axioms quotient_prefix_suffix

end A093811.SmallCofactor

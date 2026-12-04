module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Growing cofactor interactions in the primorial-wheel family

All statements are unconditional arithmetic identities and coprimality results.
They impose no prime-tuple assumption and do not assert an Erdős 647 witness.
-/

@[expose] public section

namespace Erdos647PrimeCofactors

/- The wheel definition and three elementary lemmas below are copied unchanged
from AdaptiveDivisorBoundary.lean, SHA256
5a16774ecf7256ca8556a874ea756252be5d77e912332b7d0dbf884821f33a63.
Only the namespace is different. -/

/-- A recursively constructed common multiple: one primorial at each
successive halving of the index. -/
def primorialWheel (b : ℕ) : ℕ :=
  if _hb : b = 0 then 1 else primorial b * primorialWheel (b / 2)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hb) (by decide)

theorem primorialWheel_pos (b : ℕ) : 0 < primorialWheel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    rw [primorialWheel]
    split_ifs with hb
    · omega
    · exact Nat.mul_pos (primorial_pos b)
        (ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) (by decide)))

/-- Every positive integer through `b` divides the constructed endpoint.
Remove one prime factor; the residual quotient is at most `b / 2`. -/
theorem dvd_primorialWheel (b : ℕ) :
    ∀ d : ℕ, 0 < d → d ≤ b → d ∣ primorialWheel b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro d hd hdb
    have hb : 0 < b := hd.trans_le hdb
    by_cases hd1 : d = 1
    · simp [hd1]
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    have hpd : d.minFac ≤ d := Nat.minFac_le hd
    have hq : d / d.minFac ≤ b / 2 :=
      (Nat.div_le_div_left hp.two_le (by decide)).trans (Nat.div_le_div_right hdb)
    have hqdiv := ih (b / 2) (Nat.div_lt_self hb (by decide))
      (d / d.minFac) (Nat.div_pos hpd hp.pos) hq
    have hpdiv : d.minFac ∣ primorial b :=
      hp.dvd_primorial_iff.mpr (hpd.trans hdb)
    rw [primorialWheel, dif_neg (Nat.ne_of_gt hb)]
    simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd d)] using
      Nat.mul_dvd_mul hpdiv hqdiv

/-- The positive index itself divides the endpoint, so endpoints grow
without requiring a strict monotonicity statement. -/
theorem le_primorialWheel {b : ℕ} (hb : 0 < b) : b ≤ primorialWheel b :=
  Nat.le_of_dvd (primorialWheel_pos b) (dvd_primorialWheel b b hb le_rfl)

/-- The cofactor after removing the exact shift divisor. -/
def cofactor (n k : ℕ) : ℕ := n / k - 1

theorem sub_eq_mul_cofactor {n k : ℕ} (hkn : k ∣ n) :
    n - k = k * cofactor n k := by
  rw [cofactor, Nat.mul_sub_left_distrib, Nat.mul_div_cancel' hkn, Nat.mul_one]

/-- A whole primorial survives in the quotient, so no prime up to `B`
can divide its predecessor. Positivity prevents truncated subtraction at zero. -/
theorem prime_not_dvd_cofactor
    {n B k p : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hdiv : k * primorial B ∣ n) (hp : p.Prime) (hpB : p ≤ B) :
    ¬p ∣ cofactor n k := by
  have hkdiv : k ∣ n := (Nat.dvd_mul_right k (primorial B)).trans hdiv
  have hqpos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hkdiv) hk
  have hPdiv : primorial B ∣ n / k := Nat.dvd_div_of_mul_dvd hdiv
  have hpdiv : p ∣ n / k := (hp.dvd_primorial_iff.mpr hpB).trans hPdiv
  have hcop : (n / k).Coprime (n / k - 1) :=
    (Nat.coprime_self_sub_right hqpos).mpr (by simp)
  exact hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hpdiv hcop)

/-- The removed shift has only primes up to `B`; its cofactor has none. -/
theorem shift_coprime_cofactor
    {n B k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkB : k ≤ B)
    (hdiv : k * primorial B ∣ n) : k.Coprime (cofactor n k) := by
  apply Nat.coprime_of_dvd
  intro p hp hpk
  exact prime_not_dvd_cofactor hn hk hdiv hp ((Nat.le_of_dvd hk hpk).trans hkB)

/-- A common prime of two cofactors would divide the nonzero shift
difference, contradicting the absence of all primes through `B`. -/
theorem cofactors_coprime_of_lt
    {n B k l : ℕ} (hn : 0 < n) (hk : 0 < k) (hkl : k < l) (hlB : l ≤ B)
    (hkdiv : k * primorial B ∣ n) (hldiv : l * primorial B ∣ n) :
    (cofactor n k).Coprime (cofactor n l) := by
  have hkdvd : k ∣ n := (Nat.dvd_mul_right k (primorial B)).trans hkdiv
  have hldvd : l ∣ n := (Nat.dvd_mul_right l (primorial B)).trans hldiv
  have hln : l ≤ n := Nat.le_of_dvd hn hldvd
  apply Nat.coprime_of_dvd
  intro p hp hpk hpl
  have hpk' : p ∣ n - k := by
    rw [sub_eq_mul_cofactor hkdvd]
    exact Nat.dvd_mul_left_of_dvd hpk k
  have hpl' : p ∣ n - l := by
    rw [sub_eq_mul_cofactor hldvd]
    exact Nat.dvd_mul_left_of_dvd hpl l
  have hdiff : p ∣ l - k := by
    have h := Nat.dvd_sub hpk' hpl'
    have he : n - k - (n - l) = l - k := by omega
    rwa [he] at h
  have hpB : p ≤ B :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hkl) hdiff).trans ((Nat.sub_le l k).trans hlB)
  exact prime_not_dvd_cofactor hn hk hkdiv hp hpB hpk

theorem cofactors_coprime
    {n B k l : ℕ} (hn : 0 < n)
    (hk : 0 < k) (hkB : k ≤ B) (hl : 0 < l) (hlB : l ≤ B) (hne : k ≠ l)
    (hkdiv : k * primorial B ∣ n) (hldiv : l * primorial B ∣ n) :
    (cofactor n k).Coprime (cofactor n l) := by
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact cofactors_coprime_of_lt hn hk hkl hlB hkdiv hldiv
  · exact (cofactors_coprime_of_lt hn hl hlk hkB hldiv hkdiv).symm

/-- The divisor count factors exactly under the displayed arithmetic
structure; no primality of the cofactor is assumed. -/
theorem sigma_shift_eq_mul
    {n B k : ℕ} (hn : 0 < n) (hk : 0 < k) (hkB : k ≤ B)
    (hdiv : k * primorial B ∣ n) :
    ArithmeticFunction.sigma 0 (n - k) =
      ArithmeticFunction.sigma 0 k * ArithmeticFunction.sigma 0 (cofactor n k) := by
  have hkdiv : k ∣ n := (Nat.dvd_mul_right k (primorial B)).trans hdiv
  rw [sub_eq_mul_cofactor hkdiv]
  simpa only [ArithmeticFunction.sigma_zero_apply] using
    (shift_coprime_cofactor hn hk hkB hdiv).card_divisors_mul

/-- At every shift through `b/2`, a complete primorial remains after
division by that shift in every positive multiplier of the wheel. -/
theorem shift_mul_primorial_dvd_wheel
    {b k : ℕ} (t : ℕ) (hk : 0 < k) (hkb : k ≤ b / 2) :
    k * primorial b ∣ primorialWheel b * t := by
  have hb : b ≠ 0 := by omega
  have hhalf := dvd_primorialWheel (b / 2) k hk hkb
  have hmul : k * primorial b ∣ primorial b * primorialWheel (b / 2) := by
    simpa only [Nat.mul_comm k (primorial b)] using Nat.mul_dvd_mul_left (primorial b) hhalf
  rw [primorialWheel, dif_neg hb]
  exact Nat.dvd_mul_right_of_dvd hmul t

/-- Every cofactor in the growing prefix avoids every prime through `b`.
The multiplier is only assumed positive, with no prime-tuple hypotheses. -/
theorem wheel_cofactor_rough
    {b t k p : ℕ} (ht : 0 < t) (hk : 0 < k) (hkb : k ≤ b / 2)
    (hp : p.Prime) (hpb : p ≤ b) :
    ¬p ∣ cofactor (primorialWheel b * t) k :=
  prime_not_dvd_cofactor (Nat.mul_pos (primorialWheel_pos b) ht) hk
    (shift_mul_primorial_dvd_wheel t hk hkb) hp hpb

/-- Distinct cofactors in the whole growing prefix are pairwise coprime.
This is an unconditional interaction between different variable shifts. -/
theorem wheel_cofactors_pairwise_coprime
    {b t k l : ℕ} (ht : 0 < t)
    (hk : 0 < k) (hkb : k ≤ b / 2) (hl : 0 < l) (hlb : l ≤ b / 2) (hne : k ≠ l) :
    (cofactor (primorialWheel b * t) k).Coprime (cofactor (primorialWheel b * t) l) := by
  exact cofactors_coprime (Nat.mul_pos (primorialWheel_pos b) ht)
    hk (hkb.trans (Nat.div_le_self b 2)) hl (hlb.trans (Nat.div_le_self b 2)) hne
    (shift_mul_primorial_dvd_wheel t hk hkb) (shift_mul_primorial_dvd_wheel t hl hlb)

/-- The exact divisor-count budget can be expressed through the cofactor
at every shift in the growing prefix. This establishes an equivalence of
the budgets, without claiming that either side holds. -/
theorem wheel_budget_iff
    {b t k : ℕ} (ht : 0 < t) (hk : 0 < k) (hkb : k ≤ b / 2) :
    ArithmeticFunction.sigma 0 (primorialWheel b * t - k) ≤ k + 2 ↔
      ArithmeticFunction.sigma 0 k *
        ArithmeticFunction.sigma 0 (cofactor (primorialWheel b * t) k) ≤ k + 2 := by
  rw [sigma_shift_eq_mul (Nat.mul_pos (primorialWheel_pos b) ht) hk
    (hkb.trans (Nat.div_le_self b 2)) (shift_mul_primorial_dvd_wheel t hk hkb)]

#print axioms prime_not_dvd_cofactor
#print axioms cofactors_coprime
#print axioms sigma_shift_eq_mul
#print axioms shift_mul_primorial_dvd_wheel
#print axioms wheel_cofactor_rough
#print axioms wheel_cofactors_pairwise_coprime
#print axioms wheel_budget_iff

end Erdos647PrimeCofactors


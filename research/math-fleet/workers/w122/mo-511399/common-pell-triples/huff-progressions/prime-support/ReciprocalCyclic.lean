import Mathlib

namespace W122.ReciprocalCyclic

/-- Numerator of the squared slope equality after cross multiplication. -/
def cross {F : Type*} [CommRing F] (a b : F) (m n k l : ℕ) : F :=
  (a*b)^(m+l) * ((a^n-b^n)^2 * (a^k+b^k)^2)

/-- Reciprocal squared slope. Both independent inversions preserve it. -/
def slope (r s : ℚ) : ℚ := r*(s-1)^2 / (s*(r+1)^2)

theorem invert_first {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    slope (1/r) s = slope r s := by
  have hR : r+1 ≠ 0 := by positivity
  have hI : 1/r+1 ≠ 0 := by positivity
  unfold slope
  field_simp [hR,hI,hr.ne',hs.ne'] <;> ring

theorem invert_second {r s : ℚ} (hr : 0 < r) (hs : 0 < s) :
    slope r (1/s) = slope r s := by
  have hR : r+1 ≠ 0 := by positivity
  unfold slope
  field_simp [hR,hr.ne',hs.ne'] <;> ring

theorem same_first {r s t : ℚ} (hr : 0 < r) (hs : 1 < s) (ht : 1 < t)
    (h : slope r s = slope r t) : s = t := by
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  unfold slope at h
  have e := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have eqv : (r*(r+1)^2)*((s-t)*(s*t-1)) = 0 := by linear_combination e
  have z := (mul_eq_zero.mp eqv).resolve_left (by positivity)
  rcases mul_eq_zero.mp z with eq | eq
  · exact sub_eq_zero.mp eq
  · nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]

private theorem decreasing {t : ℚ} (h0 : 0 < t) (h1 : t < 1) :
    ∀ j i : ℕ, i < j → t^j < t^i := by
  intro j
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    have step : t^(j+1) < t^j := by
      rw [pow_succ]
      simpa using mul_lt_mul_of_pos_left h1 (pow_pos h0 j)
    by_cases e : i = j
    · simpa [e] using step
    · exact step.trans (ih i (by omega))

private theorem power_gap {t : ℚ} (h0 : 0 < t) (h1 : t < 1)
    {m n k l : ℕ} (hmk : m < k) (hn : 0 < n)
    (eqn : cross 1 t m n k l = cross 1 t k l m n) :
    m+l < k+n := by
  by_contra! back
  have hnl : n < l := by omega
  have hn1 : t^n < 1 := by simpa using decreasing h0 h1 n 0 hn
  have hnl' := decreasing h0 h1 l n hnl
  have hkm' := decreasing h0 h1 k m hmk
  have hp : t^(m+l) ≤ t^(k+n) := by
    by_cases same : k+n = m+l
    · rw [same]
    · exact (decreasing h0 h1 (m+l) (k+n) (by omega)).le
  have f : (1-t^n)^2 < (1-t^l)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hnl')
      (show 0 < (1-t^l)+(1-t^n) by linarith)]
  have g : (1+t^k)^2 < (1+t^m)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hkm')
      (show 0 < (1+t^m)+(1+t^k) by positivity)]
  have middle := (mul_le_mul_of_nonneg_right hp (sq_nonneg (1-t^n))).trans_lt
    (mul_lt_mul_of_pos_left f (pow_pos h0 (k+n)))
  have lhs := mul_lt_mul_of_pos_right middle
    (show 0 < (1+t^k)^2 by positivity)
  have rhs := mul_le_mul_of_nonneg_left g.le
    (show 0 ≤ t^(k+n)*(1-t^l)^2 by positivity)
  have hlt := lhs.trans_le rhs
  exact (ne_of_lt hlt) (by simpa [cross, mul_assoc] using eqn)

private theorem homogeneous {F : Type*} [CommRing F] (z a b : F) (m n k l : ℕ) :
    cross (z*a) (z*b) m n k l = (z^(m+l)*z^n*z^k)^2 * cross a b m n k l := by
  simp only [cross, mul_pow]
  ring

private theorem integral_gap {A B m n k l : ℕ} (hB : 0 < B) (hab : B < A)
    (cop : A.Coprime B) (hk : 0 < k) (hn : 0 < n)
    (eqn : cross (A:ℤ) B m n k l = cross (A:ℤ) B k l m n) :
    k+n ≤ m+l := by
  by_contra! hlt
  let d := (k+n)-(m+l)
  have hd : 0 < d := by dsimp [d]; omega
  have split : k+n = m+l+d := by dsimp [d]; omega
  have ha : 0 < A := by omega
  have cancel :
      (((A:ℤ)^n-(B:ℤ)^n)^2 * ((A:ℤ)^k+(B:ℤ)^k)^2) =
      ((A:ℤ)*B)^d * (((A:ℤ)^l-(B:ℤ)^l)^2 * ((A:ℤ)^m+(B:ℤ)^m)^2) := by
    apply mul_left_cancel₀ (pow_ne_zero (m+l) (show (A:ℤ)*B ≠ 0 by positivity))
    simpa only [cross, split, pow_add, mul_assoc] using eqn
  obtain ⟨p,hp,hpA⟩ := Nat.exists_prime_and_dvd (show A ≠ 1 by omega)
  have hpB : ¬p ∣ B := by
    intro divides
    have z := Nat.dvd_gcd hpA divides
    change A.gcd B = 1 at cop
    rw [cop, Nat.dvd_one] at z
    exact hp.ne_one z
  letI : Fact p.Prime := ⟨hp⟩
  have az : (A : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff A p).2 hpA
  have bz : (B : ZMod p) ≠ 0 := fun h => hpB ((ZMod.natCast_eq_zero_iff B p).1 h)
  have reduced := congrArg (Int.castRingHom (ZMod p)) cancel
  simpa [az,bz,hn.ne',hk.ne',hd.ne'] using reduced

/-- No two different first exponents can have the same matched cyclic slope.
The smaller first exponent may be zero. -/
theorem no_ordered_cross {A B m n k l : ℕ} (hB : 0 < B) (hab : B < A)
    (cop : A.Coprime B) (hmk : m < k) (hn : 0 < n) :
    cross (A:ℤ) B m n k l ≠ cross (A:ℤ) B k l m n := by
  intro eqn
  have ha : 0 < A := by omega
  have haQ : (0:ℚ) < A := by exact_mod_cast ha
  have hbe : (0:ℚ) < B := by exact_mod_cast hB
  let t : ℚ := (B:ℚ)/A
  have ht : 0 < t := div_pos hbe haQ
  have ht1 : t < 1 := (div_lt_one haQ).2 (by exact_mod_cast hab)
  have scale : (A:ℚ)*t = B := by dsimp [t]; field_simp <;> ring
  have rational : cross (A:ℚ) B m n k l = cross (A:ℚ) B k l m n := by
    unfold cross at eqn ⊢
    exact_mod_cast eqn
  have scaled : cross ((A:ℚ)*1) ((A:ℚ)*t) m n k l =
      cross ((A:ℚ)*1) ((A:ℚ)*t) k l m n := by simpa [scale] using rational
  simp only [homogeneous] at scaled
  have same : ((A:ℚ)^(k+n)*(A:ℚ)^l*(A:ℚ)^m)^2 = ((A:ℚ)^(m+l)*(A:ℚ)^n*(A:ℚ)^k)^2 := by
    simp only [pow_add]
    ring
  rw [same] at scaled
  have unscaled := mul_left_cancel₀
    (show ((A:ℚ)^(m+l)*(A:ℚ)^n*(A:ℚ)^k)^2 ≠ 0 by positivity) scaled
  have large := power_gap ht ht1 hmk hn unscaled
  have small := integral_gap hB hab cop (by omega) hn eqn
  omega

private theorem slope_fraction {a b c d : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    slope (a/b) (c/d) = a*b*(c-d)^2 / (c*d*(a+b)^2) := by
  have hab : a+b ≠ 0 := by positivity
  have hdiv : a/b+1 ≠ 0 := by positivity
  unfold slope
  field_simp [hab,hdiv,ha.ne',hb.ne',hc.ne',hd.ne'] <;> ring

/-- The ratio form is the reciprocal matched-row equation itself. -/
theorem no_ordered_slopes {A B m n k l : ℕ} (hB : 0 < B) (hab : B < A)
    (cop : A.Coprime B) (hmk : m < k) (hn : 0 < n) :
    slope (((A:ℚ)/B)^m) (((A:ℚ)/B)^n) ≠
    slope (((A:ℚ)/B)^k) (((A:ℚ)/B)^l) := by
  have ha : 0 < A := by omega
  have av : (0:ℚ) < A := by exact_mod_cast ha
  have bv : (0:ℚ) < B := by exact_mod_cast hB
  intro eqn
  simp only [div_pow] at eqn
  rw [slope_fraction (pow_pos av m) (pow_pos bv m) (pow_pos av n) (pow_pos bv n),
      slope_fraction (pow_pos av k) (pow_pos bv k) (pow_pos av l) (pow_pos bv l)] at eqn
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp eqn
  apply no_ordered_cross hB hab cop hmk hn
  have z : cross (A:ℚ) B m n k l = cross (A:ℚ) B k l m n := by
    simp only [cross, pow_add, mul_pow]
    linear_combination h
  unfold cross at z ⊢
  exact_mod_cast z

end W122.ReciprocalCyclic

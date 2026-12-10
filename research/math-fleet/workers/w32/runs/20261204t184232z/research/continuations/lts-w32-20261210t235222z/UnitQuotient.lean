import Mathlib

namespace Fleet661

/-- Exact division of the squared cross distance by the common axis norm. -/
theorem unitQuotient_scaled_norm (a b Q x u v : ℤ) (h : a^2+b^2=Q) :
    (a*x-b-Q*u)^2+(b*x+a-Q*v)^2 =
      Q*((x-(a*u+b*v))^2+(1-(a*v-b*u))^2) := by
  subst Q
  ring

/-- The two split components of the normalized difference give its residue. -/
theorem unitQuotient_split_residue {K : Type*} [Field K]
    (t x c d u v : K) (hx : x = -t) (hd : d = 0) :
    (x+t-c*u)*(x-t-d*v)=2*t*c*u := by
  rw [hx,hd]
  ring

/-- A unit split component cancels in the matching-orientation residue equality. -/
theorem unitQuotient_matching_cancel {K : Type*} [Field K]
    (t z u v : K) (ht : t ≠ 0) (hz : z ≠ 0) (h2 : (2:K) ≠ 0)
    (h : 2*t*u*z=2*t*v*z) : u=v := by
  have hp : (2*t*z)*(u-v)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left
    (mul_ne_zero (mul_ne_zero h2 ht) hz))

/-- A nonzero integer imaginary coordinate divisible by a common product forces cost. -/
theorem unitQuotient_imaginary_cost (M a b : ℤ)
    (hb : b ≠ 0) (hm : M ∣ 2*b) : M^2 ≤ 4*(a^2+b^2) := by
  obtain ⟨k,hk⟩ := hm
  have hk0 : k ≠ 0 := by
    intro he
    rw [he,mul_zero] at hk
    exact hb (by omega)
  have hk1 : 1 ≤ k^2 := by
    rcases lt_or_gt_of_ne hk0 with hneg | hpos
    · have hp : 0 ≤ (k+1)*(k-1) :=
        mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith only [hp]
    · have hp : 0 ≤ (k+1)*(k-1) := mul_nonneg (by omega) (by omega)
      nlinarith only [hp]
  have hh : 0 ≤ M^2*(k^2-1) := mul_nonneg (sq_nonneg M) (sub_nonneg.mpr hk1)
  have he : 4*b^2=M^2*k^2 := by
    calc
      4*b^2=(2*b)^2 := by ring
      _=(M*k)^2 := by rw [hk]
      _=M^2*k^2 := by ring
  nlinarith only [hh,he,sq_nonneg a]

/-- Among five binary words a single coordinate separates at most six pairs. -/
theorem unitQuotient_five_bit (a b c d e : Bool) :
    (let delta := fun x y : Bool => if x ≠ y then (1:ℕ) else 0
     delta a b + delta a c + delta a d + delta a e +
     delta b c + delta b d + delta b e + delta c d + delta c e +
     delta d e) ≤ 6 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Weighted Plotkin comparison with a separate rational-divisor weight. -/
theorem unitQuotient_five_weight (W V C S : ℝ)
    (hlo : 10*(2*W-C) ≤ S) (hhi : S ≤ 6*(3*W+V)) :
    W ≤ 3*V+5*C := by
  linarith only [hlo,hhi]

/-- A nonzero split coefficient detects the one-sided zero status of a quotient. -/
theorem unitQuotient_zero_detect {K : Type*} [Field K] (t c z : K)
    (ht : t ≠ 0) (hc : c ≠ 0) (h2 : (2:K) ≠ 0) :
    2*t*c*z=0 ↔ z=0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero h2 ht) hc)
  · intro h
    rw [h,mul_zero]

end Fleet661

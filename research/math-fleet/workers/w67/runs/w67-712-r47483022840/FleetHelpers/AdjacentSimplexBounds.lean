import Mathlib

namespace FleetHelpers.AdjacentSimplexBounds

/-- The probability that a randomly incident r-face is absent and has a marked extension
controls the second falling moment of the simplex excess. Here a is the excess on a single face. -/
theorem marked_incidence {r a : ℕ} (ha : a≤r) :
    (r+1)*(a*(a-1)) ≤ (if 2≤a then r*(r-1)*(a+1) else 0) := by
  by_cases h : 2≤a
  · rw [if_pos h]
    have one : a≤r*(a+1)/(r+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<r+1)).mpr
      nlinarith only [ha]
    have A : a*(r+1)≤r*(a+1) := (Nat.le_div_iff_mul_le (by omega)).mp one
    have b := Nat.mul_le_mul_right (a-1) A
    have d := Nat.mul_le_mul_left (r*(a+1)) (Nat.sub_le_sub_right ha 1)
    nlinarith only [b,d]
  · rw [if_neg h]
    have z : a-1=0 := by omega
    rw [z,Nat.mul_zero,Nat.mul_zero]

/-- The chance of a marked missing incidence has a strictly positive rank-only lower bound. -/
theorem incidence_floor (r p z D : ℝ) (rank : 1<r)
    (mark : (r-1)*r*z ≥ (r-1)*(r-(r+1)*p)-D)
    (var : D≤(r+1)*(r-1)*p-r*(r+1)*p^2) : 1≤r^2*z := by
  have id : r*((r-1)*(r-(r+1)*p)-((r+1)*(r-1)*p-r*(r+1)*p^2)) =
      (r-1)+(r+1)*(r*p-(r-1))^2 := by ring
  have a := mul_le_mul_of_nonneg_left mark (show 0≤r by linarith)
  have b := mul_le_mul_of_nonneg_left var (show 0≤r by linarith)
  have sq := mul_nonneg (show 0≤r+1 by linarith) (sq_nonneg (r*p-(r-1)))
  by_contra! fail
  have bad := mul_lt_mul_of_pos_left fail (show 0<r-1 by linarith)
  nlinarith only [a,b,sq,id,bad]

/-- Combine the missing-incidence Cauchy bound with the local induced-forest inequality.
All inputs are limiting empirical averages of finite simplex faces. -/
theorem cubic (r B p z D gamma : ℝ) (hr : 1<r) (hb : 1<B) (hp : p<1)
    (inc : 1≤r^2*z) (hz : 0≤z)
    (joint : z^2≤(1-p)*gamma)
    (tree : 2*r + 2*r*(B-1)*gamma ≤ B*(2*(r-(r+1)*p)+D))
    (moment : D≤(r+1)*(r-1)*p-r*(r+1)*p^2) :
    2*(B-1) ≤ r^3*(1-p)*(B*(2*r+(r+1)*(r-3)*p-r*(r+1)*p^2)-2*r) := by
  have rt : 0<r := by linarith
  have u : 0≤1-p := by linarith
  have b : 0≤B-1 := by linarith
  have delta := mul_nonneg (sub_nonneg.mpr inc) (show 0≤r^2*z+1 by positivity)
  have zz : r^4*z^2≥1 := by nlinarith only [delta]
  have x : 1≤r^4*(1-p)*gamma := by
    have step := mul_le_mul_of_nonneg_left joint (show 0≤r^4 by positivity)
    nlinarith only [step,zz]
  have z1 := mul_le_mul_of_nonneg_left x (show 0≤2*(B-1) by positivity)
  have z2 := mul_le_mul_of_nonneg_left tree (show 0≤r^3*(1-p) by positivity)
  have z3 := mul_le_mul_of_nonneg_left moment (show 0≤r^3*(1-p)*B by positivity)
  nlinarith only [z1,z2,z3]

/-- Exact rational landmark for the first rank in the progression. -/
theorem rank_eight (p : ℝ) (cap : p≤7/8)
    (h : 108≤512*(1-p)*(55*(16+45*p-72*p^2)-16)) :
    p<874118123952780342446271/1000000000000000000000000 := by
  let u : ℝ := 874118123952780342446271/1000000000000000000000000
  change p<u
  by_contra! big
  have p0 : (4:ℝ)/5≤p := by dsimp [u] at big; linarith
  have pu : 0≤p-u := by linarith
  have min : 0≤1-p := by linarith
  have slope : 0≤72*(p+u)-45 := by dsimp [u]; linarith
  have drop : 55*(16+45*p-72*p^2)-16≤55*(16+45*u-72*u^2)-16 := by
    nlinarith only [mul_nonneg pu slope]
  have top : 0≤55*(16+45*u-72*u^2)-16 := by norm_num [u]
  have mul1 := mul_le_mul_of_nonneg_left drop min
  have mul2 := mul_le_mul_of_nonneg_right (show 1-p≤1-u by linarith) top
  have over : 512*(1-u)*(55*(16+45*u-72*u^2)-16)<108 := by norm_num [u]
  linarith only [h,mul1,mul2,over]

end FleetHelpers.AdjacentSimplexBounds

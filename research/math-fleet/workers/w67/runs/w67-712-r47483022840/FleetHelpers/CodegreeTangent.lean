import FleetHelpers.BoxProductMean

namespace FleetHelpers.CodegreeTangent
open FleetHelpers.BoxProductMean
noncomputable section

/-- A fifth-moment lower bound retaining the variance of the normalized codegree. -/
theorem tangent {p x : ℝ} (hp : 0≤p) (hx : 0≤x) :
    4*p^3*(x-p)^2 ≤ x^5-p^5-5*p^4*(x-p) := by
  have more : 0 ≤ (x-p)^2*(x^3+2*p*x^2+3*p^2*x) := by positivity
  nlinarith only [more]

theorem mixture_point {x p u v : ℝ} (hp : 0≤p) (hx : 0≤x) (hu : 0≤u)
    (hv : v ≤ 4*u*p^3) :
    u*p^5-v*p^2+(5*u*p^4-2*v*p)*(x-p) ≤ u*x^5-v*x^2 := by
  have h := mul_le_mul_of_nonneg_left (tangent hp hx) hu
  have h' := mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (x-p))
  nlinarith only [h,h']

theorem mixture {α : Type*} (M : Mean α) (q : α → ℝ) (hq : ∀ i,0≤q i)
    (u v : ℝ) (hu : 0≤u) (hv : v ≤ 4*u*(M.avg q)^3) :
    u*(M.avg q)^5-v*(M.avg q)^2 ≤ M.avg (fun i => u*(q i)^5-v*(q i)^2) := by
  let p := M.avg q
  let t := 5*u*p^4-2*v*p
  have h (i : α) : (u*p^5-v*p^2-t*p)+t*q i ≤ u*(q i)^5-v*(q i)^2 := by
    have h := mixture_point (nonneg M hq) (hq i) hu hv
    dsimp only [p,t]
    nlinarith only [h]
  have out := M.mono _ _ h
  rw [affine] at out
  dsimp only [p,t] at out
  nlinarith only [out]

theorem at_turan {p x y : ℝ} (hp : 5/9≤p) (hx : 0≤x) (hxy : 7290*y≤500*x) :
    210*y ≤ 4*(21*x)*p^3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤5/9) hp 3
  norm_num at h
  nlinarith only [hxy,mul_le_mul_of_nonneg_left h hx]

/-- Transfer the tangential inequality to sampled fifth and second moments.
The supplied error bounds the loss when the five leaves must be distinct. -/
theorem observed {α : Type*} (M : Mean α) (q : α → ℝ) (hq : ∀ i,0≤q i)
    (x y s t ε : ℝ) (hx : 0≤x) (hy : 0≤y) (hp : 5/9 ≤ M.avg q)
    (weights : 7290*y ≤ 500*x)
    (five : M.avg (fun i => (q i)^5) ≤ s+ε)
    (two : t ≤ M.avg (fun i => (q i)^2)) :
    21*x*(M.avg q)^5-210*y*(M.avg q)^2 ≤ 21*x*s-210*y*t+21*x*ε := by
  let A := 21*x
  let B := 210*y
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have h := mixture M q hq A B hA (at_turan hp hx weights)
  have eq : (fun i => A*(q i)^5-B*(q i)^2) =
      (fun i => A*(q i)^5+(-B)*(q i)^2) := by funext i; ring
  rw [eq,M.add,M.scale,M.scale] at h
  have first := mul_le_mul_of_nonneg_left five hA
  have second := mul_le_mul_of_nonneg_left two hB
  dsimp only [A,B] at h first second
  nlinarith only [h,first,second]

end
end FleetHelpers.CodegreeTangent

import FleetHelpers.WeakBipartiteTradeoff
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace FleetHelpers.WeakBipartiteRadical
open WeakBipartiteSampling WeakBipartiteTradeoff

theorem tangent {x y q : ℝ} (p : 5*x+3*y^2≤5) (root : 5*q+3*q^2=5) :
    x+(6*q/5)*y≤q*(1+6*q/5) := by
  nlinarith only [p,sq_nonneg (y-q),root]

theorem weighted_two {x y q k a b : ℝ} (hk : 0≤k) (hk' : k<1) (ba : b≤a)
    (bn : 0≤b) (cut : k*a≤b) (unit : a+b=1)
    (xp : x+k*y≤q*(1+k)) (yp : y+k*x≤q*(1+k)) : a*x+b*y≤q := by
  have kb : k*b≤b := by nlinarith only [mul_nonneg (le_of_lt (sub_pos.mpr hk')) bn]
  have left := mul_le_mul_of_nonneg_left xp (sub_nonneg.mpr (le_trans kb ba))
  have right := mul_le_mul_of_nonneg_left yp (sub_nonneg.mpr cut)
  have pos : 0<1-k^2 := by nlinarith only [mul_pos (sub_pos.mpr hk') (show 0<1+k by linarith only [hk])]
  apply (mul_le_mul_left pos).mp
  calc
    (1-k^2)*(a*x+b*y) = (a-k*b)*(x+k*y)+(b-k*a)*(y+k*x) := by ring
    _ ≤ (a-k*b)*(q*(1+k))+(b-k*a)*(q*(1+k)) := add_le_add left right
    _ = (1-k^2)*q*(a+b) := by ring
    _ = (1-k^2)*q := by rw [unit,mul_one]

theorem balanced_scalar {a b x y q : ℝ} (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1)
    (qp : 0≤q) (small : q<5/6) (root : 5*q+3*q^2=5)
    (p : 5*x+3*y^2≤5) (r : 5*y+3*x^2≤5)
    (h : 12*a*(a*x+b*y)≤12*a^2+5*b^2) : 3*a*b*(a*x+b*y)≤3*q/4 := by
  let k := 6*q/5
  have kn : 0≤k := by dsimp [k]; linarith only [qp]
  have ks : k<1 := by dsimp [k]; linarith only [small]
  have ab : a*b≤1/4 := by nlinarith only [sq_nonneg (a-b),congrArg (fun s : ℝ=>s^2) unit]
  by_cases cut : k*a≤b
  · have z := weighted_two kn ks ba bn cut unit (tangent p root) (tangent r root)
    have m := mul_le_mul_of_nonneg_left z (mul_nonneg an bn)
    have w := mul_le_mul_of_nonneg_right ab qp
    linarith only [m,w]
  · let u := 1/(1+k)
    let v := k/(1+k)
    have den : 0<1+k := by linarith only [kn]
    have uv : u+v=1 := by dsimp [u,v]; rw [← add_div,div_self den.ne']
    have vu : v=k*u := by dsimp [u,v]; ring
    have ae : a=1-b := by linarith only [unit]
    have bsmall : b≤v := by
      apply (le_div_iff₀ den).mpr
      rw [ae] at cut
      linarith only [cut]
    have ueq : u=1-v := by linarith only [uv]
    have mix : 12*u^2+5*v^2=12*q*u := by
      have eq : u*(1+k)=1 := by dsimp [u]; field_simp
      have rk : 1+5*k^2/12=q*(1+k) := by dsimp [k]; linarith only [root]
      calc
        12*u^2+5*v^2 = 12*u^2*(1+5*k^2/12) := by rw [vu]; ring
        _ = 12*q*u*(u*(1+k)) := by rw [rk]; ring
        _ = 12*q*u := by rw [eq,mul_one]
    have eval : profile v=3*q*u*v := by
      have t := congrArg (fun w : ℝ=>w*v) mix
      rw [ueq] at t ⊢
      unfold profile
      linarith only [t]
    have ab' : u*v≤1/4 := by nlinarith only [sq_nonneg (u-v),congrArg (fun s : ℝ=>s^2) uv]
    have rest := mul_le_mul_of_nonneg_right ab' qp
    have bound := mul_le_mul_of_nonneg_left h bn
    have base : 3*a*b*(a*x+b*y)≤profile b := by
      rw [ae] at bound ⊢
      unfold profile
      linarith only [bound]
    have zz := le_trans base (profile_mono bsmall)
    rw [eval] at zz
    linarith only [zz,rest]

variable {I J : Type*} [Fintype I] [Fintype J]

theorem upper (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1) :
    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤(Real.sqrt 85-5)/8 := by
  let q := (Real.sqrt 85-5)/6
  have sq : (Real.sqrt 85)^2=85 := Real.sq_sqrt (by norm_num)
  have sn : 0≤Real.sqrt 85 := Real.sqrt_nonneg _
  have lo : 5≤Real.sqrt 85 := by nlinarith only [sq,sn]
  have hi : Real.sqrt 85<10 := by nlinarith only [sq,sn]
  have qp : 0≤q := by dsimp [q]; linarith only [lo]
  have qs : q<5/6 := by dsimp [q]; linarith only [hi]
  have root : 5*q+3*q^2=5 := by dsimp [q]; linarith only [sq]
  obtain ⟨p,r⟩ := parabolas P Q A B free
  have z := balanced_scalar an bn ba unit qp qs root p r (averaged _ _ _ _ free a b an)
  dsimp [q] at z
  linarith only [z]

end FleetHelpers.WeakBipartiteRadical

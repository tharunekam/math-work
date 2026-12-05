import FleetHelpers.WeakBipartiteFourSample
import FleetHelpers.WeakBipartiteRadical

noncomputable section
namespace FleetHelpers.WeakBipartiteFourDensity
open Finset WeakBipartiteSampling WeakBipartiteFour WeakBipartiteFourSample CopositiveFaces

theorem tangent {x y q : ℝ} (p : 14*x+9*y^2≤14) (root : 14*q+9*q^2=14) :
    x+(9*q/7)*y≤q*(1+9*q/7) := by
  nlinarith only [p,sq_nonneg (y-q),root]

def profile (t : ℝ) := 3*t-6*t^2+25*t^3/6

theorem profile_mono {u v : ℝ} (h : u≤v) : profile u≤profile v := by
  have term : 0≤3-6*(u+v)+25*(u^2+u*v+v^2)/6 := by
    nlinarith only [sq_nonneg (u+v-1),sq_nonneg (u-v),sq_nonneg (u+v)]
  have prod := mul_nonneg (sub_nonneg.mpr h) term
  unfold profile
  linarith only [prod]

theorem balanced_scalar {a b x y q : ℝ} (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1)
    (qp : 0≤q) (small : q<7/9) (root : 14*q+9*q^2=14)
    (p : 14*x+9*y^2≤14) (r : 14*y+9*x^2≤14)
    : 3*a*b*(a*x+b*y)≤3*q/4 := by
  have h : 18*a*(a*x+b*y)≤18*a^2+7*b^2 := by
    have h1 := mul_le_mul_of_nonneg_left p (sq_nonneg a)
    nlinarith only [h1,sq_nonneg (9*a*y-7*b)]
  let k := 9*q/7
  have kn : 0≤k := by dsimp [k]; linarith only [qp]
  have ks : k<1 := by dsimp [k]; linarith only [small]
  have ab : a*b≤1/4 := by nlinarith only [sq_nonneg (a-b),congrArg (fun s : ℝ=>s^2) unit]
  by_cases cut : k*a≤b
  · have z := WeakBipartiteRadical.weighted_two kn ks ba bn cut unit (tangent p root) (tangent r root)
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
    have mix : 18*u^2+7*v^2=18*q*u := by
      have eq : u*(1+k)=1 := by dsimp [u]; field_simp
      have rk : 1+7*k^2/18=q*(1+k) := by dsimp [k]; linarith only [root]
      calc
        18*u^2+7*v^2 = 18*u^2*(1+7*k^2/18) := by rw [vu]; ring
        _ = 18*q*u*(u*(1+k)) := by rw [rk]; ring
        _ = 18*q*u := by rw [eq,mul_one]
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

theorem upper (ground : nonnegative matrix univ)
    (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1) :
    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤(5*Real.sqrt 7-7)/12 := by
  let q := (5*Real.sqrt 7-7)/9
  have sq : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
  have sn : 0≤Real.sqrt 7 := Real.sqrt_nonneg _
  have lo : 7/5≤Real.sqrt 7 := by nlinarith only [sq,sn]
  have hi : Real.sqrt 7<14/5 := by nlinarith only [sq,sn]
  have qp : 0≤q := by dsimp [q]; linarith only [lo]
  have qs : q<7/9 := by dsimp [q]; linarith only [hi]
  have root : 14*q+9*q^2=14 := by dsimp [q]; linarith only [sq]
  obtain ⟨p,r⟩ := tradeoff ground P Q A B free
  have z := balanced_scalar an bn ba unit qp qs root p r
  dsimp [q] at z
  linarith only [z]

end FleetHelpers.WeakBipartiteFourDensity

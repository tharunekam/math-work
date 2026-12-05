import FleetHelpers.WeakBipartiteSeventeen

noncomputable section
namespace FleetHelpers.WeakBipartiteTradeoff
open WeakBipartiteSampling WeakBipartiteSeventeen
variable {I J : Type*} [Fintype I] [Fintype J]

theorem averaged (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) (a b : ℝ) (an : 0≤a) :
    12*a*(a*meanA P Q A+b*meanB P Q B)≤12*a^2+5*b^2 := by
  have h : (sample3 Q fun s=>4*a*(a*xCount P A s+b*yCount P B s))≤
      sample3 Q (fun _=>12*a^2+5*b^2) :=
    monotone Q fun _=>monotone Q fun _=>monotone Q fun _=>preliminary P A B free a b an _
  have eq : (sample3 Q fun s=>4*a*(a*xCount P A s+b*yCount P B s))=
      4*a*(a*sample3 Q (xCount P A)+b*sample3 Q (yCount P B)) := by
    simp only [sample3,mul_av,add_av]
  have z : (sample3 Q fun _=>12*a^2+5*b^2)=12*a^2+5*b^2 := by simp only [sample3,const_av]
  rw [eq,z,projectionX,projectionY] at h
  linarith only [h]

theorem parabola (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) : 5*meanA P Q A+3*(meanB P Q B)^2≤5 := by
  have h := averaged P Q A B free 5 (6*meanB P Q B) (by norm_num)
  linarith only [h]

theorem rotate (P : Law I) (Q : Law J) (f : I→J→J→ℝ) :
    (av Q fun j=>av Q fun k=>av P fun i=>f i j k)=av P (fun i=>av Q fun j=>av Q fun k=>f i j k) := by
  have inner (j : J) : (av Q fun k=>av P fun i=>f i j k)=av P (fun i=>av Q fun k=>f i j k) :=
    swap _ _ _
  simp only [inner]
  exact swap _ _ _

theorem parabolas (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) :
    5*meanA P Q A+3*(meanB P Q B)^2≤5 ∧ 5*meanB P Q B+3*(meanA P Q A)^2≤5 := by
  let C := fun j l i=>B i j l
  let D := fun j i k=>A i k j
  have fl : squareFree C D := by
    intro j l i k h
    exact free i k j l ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩
  have hc : meanA Q P C=meanB P Q B := rotate P Q _
  have hd : meanB Q P D=meanA P Q A := (rotate Q P _).symm
  have hh := parabola Q P C D fl
  rw [hc,hd] at hh
  exact ⟨parabola P Q A B free,hh⟩

def profile (t : ℝ) := 3*t-6*t^2+17*t^3/4

theorem profile_mono {u v : ℝ} (h : u≤v) : profile u≤profile v := by
  have term : 0≤3-6*(u+v)+17*(u^2+u*v+v^2)/4 := by
    nlinarith only [sq_nonneg (17*(u+v)-16),sq_nonneg (u-v)]
  have prod := mul_nonneg (sub_nonneg.mpr h) term
  unfold profile
  linarith only [prod]

theorem rational_scalar (a b x y : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1)
    (p : 5*x+3*y^2≤5) (q : 5*y+3*x^2≤5)
    (h : 12*a*(a*x+b*y)≤12*a^2+5*b^2) : 3*a*b*(a*x+b*y)≤557/1056 := by
  have xp : 432*x+360*y≤557 := by nlinarith only [p,sq_nonneg (36*y-25)]
  have yp : 432*y+360*x≤557 := by nlinarith only [q,sq_nonneg (36*x-25)]
  by_cases near : 5*a≤6*b
  · have left := mul_le_mul_of_nonneg_left xp (show 0≤6*a-5*b by linarith only [ba,bn])
    have right := mul_le_mul_of_nonneg_left yp (sub_nonneg.mpr near)
    have mix : 792*(a*x+b*y)≤557 := by linarith only [left,right,unit]
    have m := mul_le_mul_of_nonneg_left mix (mul_nonneg an bn)
    have ab : a*b≤1/4 := by nlinarith only [sq_nonneg (a-b),congrArg (fun s : ℝ=>s^2) unit]
    linarith only [m,ab]
  · have small : b≤5/11 := by linarith only [near,unit]
    have bind := mul_le_mul_of_nonneg_left h bn
    have ae : a=1-b := by linarith only [unit]
    have est := profile_mono small
    unfold profile at est
    rw [ae] at bind ⊢
    linarith only [bind,est]

theorem rational_upper (P : Law I) (Q : Law J) (A : I→I→J→Bool) (B : I→J→J→Bool)
    (free : squareFree A B) (a b : ℝ) (an : 0≤a) (bn : 0≤b) (ba : b≤a) (unit : a+b=1) :
    3*a*b*(a*meanA P Q A+b*meanB P Q B)≤557/1056 := by
  obtain ⟨p,q⟩ := parabolas P Q A B free
  exact rational_scalar a b _ _ an bn ba unit p q (averaged _ _ _ _ free a b an)

end FleetHelpers.WeakBipartiteTradeoff

import ThreePrimeIntrinsicStar
import ThreePrimeLastOrder

namespace Erdos132.ThreePrimeBalance
open Erdos132.ThirtyStarSieve

def triangleLeft (i : Fin 4) : Fin 80 := ⟨logZeta (-(i.val:ℤ)-1),by fin_cases i <;> decide +kernel⟩
def triangleRight (i : Fin 4) : Fin 80 := ⟨logZeta (4-(i.val:ℤ)),by fin_cases i <;> decide +kernel⟩

theorem triangle_rows : ∀ i : Fin 4,
    triangleLeft i ≠ triangleRight i ∧ arm (triangleLeft i).val (triangleRight i).val=false := by
  decide +kernel

theorem no_chart_triangle_arm {K : Type*} [Field K] (x : K) (three : (3:K)=0)
    (fifth : x^4+x^3+x^2+x+1=0) (different : x≠1) (i : Fin 4) :
    ¬rawArm (2+x) ((2+x)^(triangleLeft i).val) ((2+x)^(triangleRight i).val) := by
  intro raw
  have h := raw_to_field x three fifth different _ _ (triangle_rows i).1 raw
  have yes := field_arm_sound x three fifth different (triangleLeft i).isLt (triangleRight i).isLt h
  rw [(triangle_rows i).2] at yes
  contradiction

private theorem triangle_span (i : Fin 4) : ∃ b c d : ℕ, (i.val+1)*b+5*c=1+30*d := by
  fin_cases i
  · exact ⟨1,0,0,by decide⟩
  · exact ⟨3,5,1,by decide⟩
  · exact ⟨2,5,1,by decide⟩
  · exact ⟨4,3,1,by decide⟩

theorem no_integral_triangle_grid {R K : Type*} [CommRing R] [Field K]
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    {n : ℕ} (hn : 0<n) (en : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n) (a s : Rˣ)
    (ss : emb (s:R)=standard^5) (i : Fin 4) (aa : emb (a:R)=standard^(i.val+1))
    (contact : integralArm emb red n a⁻¹ (s/a)) : False := by
  obtain ⟨b,c,d,identity⟩ := triangle_span i
  let w := a^b*s^c
  have std : emb (w:R)=standard := by
    change emb ((a^b*s^c:Rˣ):R)=standard
    simp only [Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow,aa,ss,←pow_mul,←pow_add]
    rw [identity,pow_add,pow_one,pow_mul,standard_root.pow_eq_one,one_pow,mul_one]
  let x := -red (w:R)
  have wp : IsPrimitiveRoot (emb (w:R)) 30 := std.symm ▸ standard_root
  obtain ⟨fifth,ne⟩ := reduce_thirtieth emb inj red (w:R) wp three
  let F := Units.map emb.toMonoidHom
  let G := Units.map red.toMonoidHom
  have unitval (u : Rˣ) (j : ℤ) (eq : (F u:ℂ)=standard^j) :
      red (u:R)=(2+x)^(logZeta j) := by
    have uw : u=w^j := by
      apply Units.ext
      apply inj
      change (F u:ℂ)=(F (w^j):ℂ)
      rw [map_zpow,Units.val_zpow_eq_zpow_val]
      change (F u:ℂ)=(emb (w:R))^j
      rw [std]
      exact eq
    change (G u:K)=_
    rw [uw,map_zpow,Units.val_zpow_eq_zpow_val]
    have reduced : (G w:K) = -x := (neg_neg _).symm
    rw [reduced]
    exact signed_exponent x three fifth ne j
  have nz := standard_root.ne_zero (by decide)
  have A : (F a:ℂ)=standard^((i.val:ℤ)+1) := by simpa using aa
  have T : (F s:ℂ)=standard^(5:ℤ) := by exact_mod_cast ss
  have left : red ((a⁻¹:Rˣ):R)=(2+x)^(triangleLeft i).val := by
    apply unitval _ (-(i.val:ℤ)-1)
    rw [map_inv,Units.val_inv_eq_inv_val,A]
    have exponent : -(i.val:ℤ)-1= -((i.val:ℤ)+1) := by ring
    rw [exponent,zpow_neg]
  have right : red ((s/a:Rˣ):R)=(2+x)^(triangleRight i).val := by
    apply unitval _ (4-(i.val:ℤ))
    rw [map_div,Units.val_div_eq_div_val,T,A]
    have exponent : 4-(i.val:ℤ)=5-((i.val:ℤ)+1) := by ring
    rw [exponent,zpow_sub₀ nz]
  have raw := integral_to_raw emb inj red three w (a⁻¹) (s/a) std hn en hz contact
  rw [left,right] at raw
  apply no_chart_triangle_arm x three fifth ne i
  simpa only [x,sub_eq_add_neg] using raw

end Erdos132.ThreePrimeBalance

#print axioms Erdos132.ThreePrimeBalance.triangle_rows
#print axioms Erdos132.ThreePrimeBalance.no_integral_triangle_grid

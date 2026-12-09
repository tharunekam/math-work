import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Tactic

namespace BealCM.FiveFibre.Normalization
noncomputable section

private theorem perturb_unit {R : Type*} [CommRing R] {d c : R}
    (hd : d ∈ (⊥ : Ideal R).jacobson) (hc : IsUnit c) (s : R) : IsUnit (c+d*s) := by
  obtain ⟨q,rfl⟩ := hc
  have H := (Ideal.mem_jacobson_bot.mp hd) (s*(↑q⁻¹ : R))
  have e : (d*(s*(↑q⁻¹ : R))+1)*(↑q : R)=(↑q : R)+d*s := by
    simp [add_mul,mul_assoc,add_comm]
  rw [←e]
  exact H.mul q.isUnit

/-- Both Newton constants are units already in the original completed order.
No chosen extension of the five-adic valuation is required. -/
theorem exact_radical_powers {R : Type*} [CommRing R]
    [IsAdicComplete (Ideal.span ({5}:Set R)) R] (a b e c : R)
    (hb : b^5=a) (hc : a^5-a=5*c) (huc : IsUnit c)
    (he : (e^2+1)^4+(e^2+1)^3+(e^2+1)^2+(e^2+1)+1=0) :
    ∃ u v : Rˣ,(b-a)^5=5*(u:R) ∧ e^8=5*(v:R) := by
  let d := b-a
  let s := a^4+2*a^3*d+2*a^2*d^2+a*d^3
  let t := 2*e+2*e^3+e^5
  let U := -(c+d*s)
  let V := -(1+e*t)
  have hU : d^5=5*U := by
    dsimp [d,U,s]
    linear_combination hb-hc
  have hV : e^8=5*V := by
    dsimp [V,t]
    linear_combination he
  let J := (⊥:Ideal R).jacobson
  have h5 : (5:R)∈J :=
    IsAdicComplete.le_jacobson_bot (Ideal.span ({5}:Set R)) (Ideal.subset_span (by simp))
  have hd : d∈J := (Ideal.isRadical_jacobson (⊥:Ideal R)) <|
    ⟨5,by rw [hU]; exact J.mul_mem_right U h5⟩
  have hh : e∈J := (Ideal.isRadical_jacobson (⊥:Ideal R)) <|
    ⟨8,by rw [hV]; exact J.mul_mem_right V h5⟩
  have hu : IsUnit U := (perturb_unit hd huc s).neg
  have hv : IsUnit V := (perturb_unit hh isUnit_one t).neg
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  exact ⟨u,v,by simpa only [hu] using hU,by simpa only [hv] using hV⟩

/-- Bézout's identity 2/5−3/8=1/40 realized by an actual field element.
The equations express all three original radical generators in terms of powers
of π up to units of the original order. -/
theorem uniformizer_equations {K : Type*} [Field K] (p d e u v : K)
    (hp : p≠0) (hv : v≠0) (hd : d^5=p*u) (he : e^8=p*v) :
    let π := d^2/e^3
    π^5*v^2=e*u^2 ∧ π^8*v^3=d*u^3 ∧ π^40*v^15=p*u^16 := by
  let π := d^2/e^3
  have he0 : e≠0 := by
    intro h
    rw [h,zero_pow (by decide : 8≠0)] at he
    exact (mul_ne_zero hp hv) he.symm
  have e2 : e^16=p^2*v^2 := by
    calc e^16=(e^8)^2 := by ring
         _=p^2*v^2 := by rw [he]; ring
  have e3 : e^24=p^3*v^3 := by
    calc e^24=(e^8)^3 := by ring
         _=p^3*v^3 := by rw [he]; ring
  have A : π^5*v^2=e*u^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hp)
    calc π^5*v^2*p^2=π^5*(p^2*v^2) := by ring
         _=π^5*e^16 := by rw [e2]
         _=e*(d^5)^2 := by dsimp [π]; field_simp [he0]; ring
         _=e*u^2*p^2 := by rw [hd]; ring
  have B : π^8*v^3=d*u^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hp)
    calc π^8*v^3*p^3=π^8*(p^3*v^3) := by ring
         _=π^8*e^24 := by rw [e3]
         _=d*(d^5)^3 := by dsimp [π]; field_simp [he0]; ring
         _=d*u^3*p^3 := by rw [hd]; ring
  refine ⟨A,B,?_⟩
  apply mul_right_cancel₀ hv
  calc π^40*v^15*v=(π^5*v^2)^8 := by ring
       _=(e*u^2)^8 := by rw [A]
       _=e^8*u^16 := by ring
       _=p*u^16*v := by rw [he]; ring

#print axioms exact_radical_powers
#print axioms uniformizer_equations
end
end BealCM.FiveFibre.Normalization

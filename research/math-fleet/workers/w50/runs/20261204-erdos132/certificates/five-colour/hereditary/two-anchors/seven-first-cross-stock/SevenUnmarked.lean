import SevenFourSpoke

namespace Erdos132.SevenUnmarked
open scoped ComplexConjugate

private theorem mod_pow {m : ℕ} {z : ℂ} (unit : z^m=1) (t : ℕ) : z^(t%m)=z^t := by
  calc
    z^(t%m)=z^(t%m)*(z^m)^(t/m) := by rw [unit,one_pow,mul_one]
    _=z^t := by rw [←pow_mul,←pow_add,Nat.mod_add_div]

private theorem chord_sq (p z : ℂ) :
    (dist p z:ℂ)^2=(p-z)*(conj p-conj z) := by
  rw [←map_sub,Complex.dist_eq,Complex.mul_conj']
  norm_cast

private theorem sphere_two {p a b c : ℂ} (pn : p≠0) (au : ‖a‖=1) (bu : ‖b‖=1) (cu : ‖c‖=1)
    (ab : a≠b) (ac : a≠c) (e₁ : dist p a=dist p b) (e₂ : dist p a=dist p c) : b=c := by
  let q:ℂ:=(dist p a:ℂ)^2
  let t:ℂ:=p*conj p+1-q
  have pol (v : ℂ) (unit : ‖v‖=1) (eq : dist p a=dist p v) :
      conj p*v^2-t*v+p=0 := by
    have cv : v*conj v=1 := by rw [Complex.mul_conj',unit];norm_num
    have row : q=(p-v)*(conj p-conj v) := by rw [show q=(dist p a:ℂ)^2 from rfl,eq,chord_sq]
    dsimp only [t]
    rw [row]
    linear_combination (v-p)*cv
  have va:=pol a au rfl
  have vb:=pol b bu e₁
  have vc:=pol c cu e₂
  have split (v : ℂ) (ne : a≠v) (h : conj p*v^2-t*v+p=0) : conj p*(a+v)=t := by
    have fact : (a-v)*(conj p*(a+v)-t)=0 := by linear_combination va-h
    exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr ne))
  have eq : conj p*(b-c)=0 := by linear_combination split b ab vb-split c ac vc
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by simpa using pn))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem three_match : ∀f : Fin 7→Fin 3,∃i j k : Fin 7,
    i≠j ∧ i≠k ∧ j≠k ∧ f i=f j ∧ f i=f k := by decide +kernel

theorem cross {z w p : ℂ} (prim : IsPrimitiveRoot z 7) (pn : p≠0)
    (covered : ∀t<7,∃h<10,dist p (z^t)=FourSpokeChart.old 7 z w h) :
    ∃v<7,∃b<7,dist p (z^v)=dist 1 (w*z^b) := by
  classical
  by_contra no
  have assigned (u : Fin 7) : ∃v : Fin 3,dist p (z^u.val)=dist 1 (z^(v.val+1)) := by
    obtain ⟨h,hh,e⟩:=covered u.val u.isLt
    by_cases d : h<3
    · exact ⟨⟨h,d⟩,by simpa [FourSpokeChart.old,d] using e⟩
    · exact False.elim (no ⟨u.val,u.isLt,h-3,by omega,by simpa [FourSpokeChart.old,d] using e⟩)
  choose f eq using assigned
  obtain ⟨a,b,c,ab,ac,bc,hb,hc⟩:=three_match f
  have injective : Function.Injective (fun j : Fin 7=>z^j.val) := by
    intro i j e
    exact Fin.ext (prim.pow_inj i.isLt j.isLt e)
  have unit (j : Fin 7) : ‖z^j.val‖=1 := by rw [norm_pow,prim.norm'_eq_one (by decide),one_pow]
  apply bc
  apply injective
  apply sphere_two pn (unit a) (unit b) (unit c) (fun e=>ab (injective e)) (fun e=>ac (injective e))
  · rw [eq a,eq b,hb]
  · rw [eq a,eq c,hc]

theorem impossible {z w p : ℂ} (prim : IsPrimitiveRoot z 7) (wu : ‖w‖=1) (away : w^14≠1)
    (pn : p≠0) (outside : ‖p‖≠1)
    (covered : ∀t<7,∃h<10,dist p (z^t)=FourSpokeChart.old 7 z w h) : False := by
  obtain ⟨v,hv,b,hb,mark⟩:=cross prim pn covered
  let q:=p/z^v
  let c:=w*z^b
  have unit (j : ℕ) : ‖z^j‖=1 := by rw [norm_pow,prim.norm'_eq_one (by decide),one_pow]
  have nz : z^v≠0 := by intro e;have h:=unit v;rw [e,norm_zero] at h;norm_num at h
  have normq : ‖q‖=‖p‖ := by rw [show q=p/z^v from rfl,norm_div,unit,div_one]
  have normc : ‖c‖=1 := by rw [show c=w*z^b from rfl,norm_mul,wu,unit,one_mul]
  have phase : c^14≠1 := by
    have zb : (z^b)^7=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,prim.pow_eq_one,one_pow]
    have val : (z^b)^14=1 := by rw [show 14=7*2 by decide,pow_mul,zb,one_pow]
    simpa [c,mul_pow,val] using away
  have iso (t : ℕ) : dist q (z^t)=dist p (z^(t+v)) := by
    rw [Complex.dist_eq,Complex.dist_eq,pow_add]
    have id : (q-z^t)*z^v=p-z^t*z^v := by dsimp [q];field_simp [nz]
    rw [←id,norm_mul,unit,mul_one]
  apply SevenFourSpoke.normalized prim normc phase (div_ne_zero pn nz) (fun h=>outside (normq.symm.trans h))
  · have h:=iso 0
    simpa [FourSpokeChart.old,c,mark] using h
  · intro t ht
    obtain ⟨h,hh,observed⟩:=covered ((t+v)%7) (Nat.mod_lt _ (by decide))
    rw [mod_pow prim.pow_eq_one] at observed
    by_cases small : h<3
    · exact ⟨h,hh,by simpa [FourSpokeChart.old,small,iso] using observed⟩
    · let j:=(h-3+7-b)%7
      have bound : j<7:=Nat.mod_lt _ (by decide)
      have transfer : c*z^j=w*z^(h-3) := by
        dsimp [c,j]
        rw [mul_assoc,mod_pow prim.pow_eq_one,←pow_add,show b+(h-3+7-b)=h-3+7 by omega,
          pow_add,prim.pow_eq_one,mul_one]
      refine ⟨j+3,by omega,?_⟩
      rw [iso]
      simpa [FourSpokeChart.old,small,show ¬j+3<3 by omega,transfer] using observed

end Erdos132.SevenUnmarked
#print axioms Erdos132.SevenUnmarked.cross
#print axioms Erdos132.SevenUnmarked.impossible

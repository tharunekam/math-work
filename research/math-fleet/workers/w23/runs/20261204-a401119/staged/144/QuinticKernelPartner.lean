import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuinticTraceField
import FleetResearch.W23.A401119.QuinticTracePairs
import Mathlib

namespace MathFleet.W23.A401119

section

theorem opposite_finite_outside {A : Type*} (U S : Finset A) (h : S.card < U.card) :
    ∃ x∈U,x∉S := by
  by_contra! hn
  exact (Nat.not_le_of_lt h) (Finset.card_le_card hn)

end

section

theorem opposite_cube_plane_identity {K : Type*} [Field K] [CharP K 2] (x y z : K) :
    x^3+y^3+z^3+(x+y)^3+(x+z)^3+(y+z)^3+(x+y+z)^3=0 := by
  linear_combination (2*(x^3+y^3+z^3)+3*(x^2*y+x*y^2+x^2*z+x*z^2+y^2*z+y*z^2+x*y*z))*
    CharTwo.add_self_eq_zero (1:K)

end

section

theorem opposite_trace_cube_witness {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (L : K →+ ZMod 2) (hL : ∃ t : K,L t=1) (hc : 8 < Fintype.card K) :
    ∃ w : K,w≠0 ∧ L w=0 ∧ L (w^3)=0 := by
  classical
  let U := Finset.univ.filter (fun x : K => L x=0)
  obtain ⟨t,ht⟩ := hL
  have mem (x : K) : x∈U ↔ L x=0 := by simp [U]
  have nz (x : ZMod 2) (hx : x≠0) : x=1 := by fin_cases x <;> simp_all
  have sub : (Finset.univ : Finset K) ⊆ U∪U.image (fun x => x+t) := by
    intro x _
    by_cases h : L x=0
    · exact Finset.mem_union_left _ ((mem x).mpr h)
    · apply Finset.mem_union_right _
      exact Finset.mem_image.mpr ⟨x+t,(mem _).mpr (by rw [map_add,nz _ h,ht];decide),
        CharTwo.add_cancel_right x t⟩
  have hb := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,Finset.card_image_of_injective _ (fun a b e => add_right_cancel e)] at hb
  have hU : 4 < U.card := by omega
  obtain ⟨x,hx,hx0⟩ := opposite_finite_outside U {0} (by simp;omega)
  have x0 : x≠0 := fun e => hx0 (Finset.mem_singleton.mpr e)
  obtain ⟨y,hy,hyE⟩ := opposite_finite_outside U {0,x} (by
    have h := Finset.card_insert_le (0:K) ({x}:Finset K)
    simp only [Finset.card_singleton] at h
    omega)
  have y0 : y≠0 := fun e => hyE (Finset.mem_insert.mpr (Or.inl e))
  have yx : y≠x := fun e => hyE (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr e)))
  let A : Finset K := {0,x,y,x+y}
  have hA : A.card ≤ 4 := by
    dsimp [A]
    have h1 := Finset.card_insert_le (0:K) ({x,y,x+y}:Finset K)
    have h2 := Finset.card_insert_le x ({y,x+y}:Finset K)
    have h3 := Finset.card_insert_le y ({x+y}:Finset K)
    simp only [Finset.card_singleton] at h3
    omega
  obtain ⟨z,hz,hzE⟩ := opposite_finite_outside U A (lt_of_le_of_lt hA hU)
  have zn : z≠0 ∧ z≠x ∧ z≠y ∧ z≠x+y := by
    simpa only [A,Finset.mem_insert,Finset.mem_singleton,not_or] using hzE
  have hxy : x+y≠0 := fun h => yx (CharTwo.add_eq_zero.mp h).symm
  have hxz : x+z≠0 := fun h => zn.2.1 (CharTwo.add_eq_zero.mp h).symm
  have hyz : y+z≠0 := fun h => zn.2.2.1 (CharTwo.add_eq_zero.mp h).symm
  have hxyz : x+y+z≠0 := fun h => zn.2.2.2 (CharTwo.add_eq_zero.mp h).symm
  have lx := (mem x).mp hx
  have ly := (mem y).mp hy
  have lz := (mem z).mp hz
  by_contra! hbad
  have all1 (v : K) (hv : v≠0) (hl : L v=0) : L (v^3)=1 := nz _ (hbad v hv hl)
  have e := congrArg L (opposite_cube_plane_identity x y z)
  simp only [map_add,map_zero,all1 x x0 lx,all1 y y0 ly,all1 z zn.1 lz,
    all1 (x+y) hxy (by rw [map_add,lx,ly,add_zero]),
    all1 (x+z) hxz (by rw [map_add,lx,lz,add_zero]),
    all1 (y+z) hyz (by rw [map_add,ly,lz,add_zero]),
    all1 (x+y+z) hxyz (by rw [map_add,map_add,lx,ly,lz,add_zero,add_zero])] at e
  exact (by decide : (1:ZMod 2)+1+1+1+1+1+1≠0) e

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_odd_trace_one {m : ℕ} (hm : 0 < m) (ho : Odd m) :
    Algebra.trace (ZMod 2) (GaloisField 2 m) 1=1 := by
  have ht : Algebra.trace (ZMod 2) (GaloisField 2 m) 1=m • (1:ZMod 2) := by
    simpa only [map_one,GaloisField.finrank 2 hm.ne'] using
      (Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 m) 1)
  obtain ⟨t,hm'⟩ := ho
  rw [ht,nsmul_one,hm',Nat.cast_add,Nat.cast_mul,Nat.cast_two,Nat.cast_one]
  have h2 : (2:ZMod 2)=0 := by decide
  rw [h2,zero_mul,zero_add]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_kernel_parameter_iff (F : K →+* K) (T u : K) :
    oppositeLinear F T u=0 ↔ T*(F u+u)=F u+u^2 := by
  unfold oppositeLinear
  constructor <;> intro he
  · linear_combination he-CharTwo.add_self_eq_zero (F u+u^2)
  · linear_combination he+CharTwo.add_self_eq_zero (F u+u^2)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_quartic_kernel_witness {w h : K} (hw : w≠0) (h1 : w^3≠1)
    (has : h^2+h=w^3) :
    h≠0 ∧ h≠1 ∧ oppositeLinear (iterateFrobenius K 2 2) (w^4/(w^4+w)) h=0 := by
  have hw3 : w^3≠0 := pow_ne_zero _ hw
  have hh0 : h≠0 := by rintro rfl;apply hw3;simpa using has.symm
  have hh1 : h≠1 := by rintro rfl;apply hw3;simpa [CharTwo.add_self_eq_zero] using has.symm
  have hz : w^3+1≠0 := fun e => h1 (CharTwo.add_eq_zero.mp e)
  have hT : (w^4/(w^4+w))*(w^3+1)=w^3 := by
    have hb : w^4+w=w*(w^3+1) := by ring
    rw [hb]
    field_simp [hw,hz]
  have hsq : h^4+h^2=(w^3)^2 := by
    have he := congrArg (fun a : K => a^2) has
    have hp : (h^2+h)^2=(h^2)^2+h^2 := by
      change (h^2+h)^(2^1)=(h^2)^(2^1)+h^(2^1)
      rw [add_pow_char_pow]
    simpa only [hp,←pow_mul] using he
  have h4 : h^4+h=w^3*(w^3+1) := by linear_combination hsq+has-CharTwo.add_self_eq_zero (h^2)
  refine ⟨hh0,hh1,(opposite_kernel_parameter_iff _ _ _).mpr ?_⟩
  change w^4/(w^4+w)*(h^4+h)=h^4+h^2
  rw [h4,hsq,mul_left_comm,hT,pow_two]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_quartic_trace_preimage {m : ℕ} (hm : 0 < m) (ho : Odd m) {w : GaloisField 2 m}
    (hw : Algebra.trace (ZMod 2) (GaloisField 2 m) w=0) : ∃ v : GaloisField 2 m,v^4+v=w^4 := by
  let L := Algebra.trace (ZMod 2) (GaloisField 2 m)
  have ht : L 1=1 := opposite_odd_trace_one hm ho
  obtain ⟨a,ha⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' w).mpr hw
  have hh : ∃ b : GaloisField 2 m,b^2+b=w ∧ L b=0 := by
    by_cases hz : L a=0
    · exact ⟨a,ha,hz⟩
    · have h1 : L a=1 := by generalize L a=t at hz ⊢;fin_cases t <;> simp_all
      refine ⟨a+1,?_,?_⟩
      · linear_combination ha+CharTwo.add_self_eq_zero (a+1)
      · rw [map_add,ht,h1];decide
  obtain ⟨b,hb,htb⟩ := hh
  obtain ⟨x,hx⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' b).mpr htb
  have he : x^4+x=w := by
    rw [←hb,←hx]
    linear_combination -(x^2)*CharTwo.add_self_eq_zero (x+1)
  refine ⟨x^4,?_⟩
  change (x^4)^4+x^4=w^4
  calc
    _=(x^4+x)^(2^2) := (add_pow_char_pow _ _ 2 2).symm
    _=_ := by rw [he]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_inverse_partner_iff (F : K →+* K) {T y : K} (hy : y≠0) :
    oppositeTraceMap F (T+y⁻¹)=oppositeTraceMap F T ↔ F T*F y=(T+1)*y+1 := by
  rw [opposite_trace_pair_iff,map_inv₀]
  have hf : F y≠0 := (map_ne_zero F).mpr hy
  constructor <;> intro h
  · field_simp [hy,hf] at h
    linear_combination h
  · field_simp [hy,hf]
    linear_combination h

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_partner_of_trace (F : K →+* K) {w v : K} (hw0 : w≠0) (hfw : F w≠w)
    (hv : F v+v=F w) :
    ∃ d : K,d≠0 ∧ oppositeTraceMap F (F w/(F w+w)+d)=oppositeTraceMap F (F w/(F w+w)) := by
  have hfw0 : F w≠0 := (map_ne_zero F).mpr hw0
  have hff0 : F (F w)≠0 := (map_ne_zero F).mpr hfw0
  have hb : F w+w≠0 := fun e => hfw (CharTwo.add_eq_zero.mp e)
  have hfb : F (F w)+F w≠0 := fun e => hb (F.injective (by simpa only [map_add,map_zero] using e))
  have hv0 : v≠0 := by rintro rfl;rw [map_zero,add_zero] at hv;exact hfw0 hv.symm
  let T := F w/(F w+w)
  let eta := (F w+w)/(w*F w)
  have heta : eta≠0 := div_ne_zero hb (mul_ne_zero hw0 hfw0)
  have h1 : (T+1)*eta=(F w)⁻¹ := by
    dsimp only [T,eta]
    field_simp [hw0,hfw0,hb]
    linear_combination CharTwo.add_self_eq_zero (F w)
  have h2 : F T*F eta=(F w)⁻¹ := by
    dsimp only [T,eta]
    simp only [map_div₀,map_add,map_mul]
    field_simp [hff0,hfw0,hfb]
  refine ⟨(eta*v)⁻¹,inv_ne_zero (mul_ne_zero heta hv0),?_⟩
  apply (opposite_inverse_partner_iff F (mul_ne_zero heta hv0)).mpr
  rw [map_mul,←mul_assoc,h2,←mul_assoc,h1]
  have hfv : F v=v+F w := by linear_combination hv-CharTwo.add_self_eq_zero v
  rw [hfv,mul_add,inv_mul_cancel₀ hfw0]

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_quartic_fixed_binary {m : ℕ} (hm : 0 < m) (ho : Odd m)
    {v : GaloisField 2 m} (hv : v≠0) (he : v^4=v) : v=1 := by
  have h3 : v^3=1 := by apply mul_right_cancel₀ hv;rw [←pow_succ,one_mul];exact he
  have hh : (v+1)*(v^2+v+1)=0 := by
    linear_combination h3+CharTwo.add_self_eq_zero (v^2+v+1)
  rcases mul_eq_zero.mp hh with h|h
  · exact CharTwo.add_eq_zero.mp h
  · have has : v^2+v=1 := CharTwo.add_eq_zero.mp h
    have hzero := (galoisField_artinSchreier_iff_algebraTrace hm.ne' 1).mp ⟨v,has⟩
    rw [opposite_odd_trace_one hm ho] at hzero
    exact (one_ne_zero hzero).elim

end

end MathFleet.W23.A401119

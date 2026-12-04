import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OppositeCrossTerms
import Mathlib

namespace MathFleet.W23.A401119

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def oppositeFixed [Fintype K] [DecidableEq K] (F : K →+* K) : Finset K :=
  Finset.univ.filter (fun u => F u=u)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def oppositeDirectionPairs [Fintype K] [DecidableEq K] (F : K →+* K) : Finset (K×K) :=
  Finset.univ.filter (fun p => p.1≠p.2 ∧ oppositeTraceMap F p.1=oppositeTraceMap F p.2)

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_linear_add (F : K →+* K) (T u v : K) :
    oppositeLinear F T (u+v)=oppositeLinear F T u+oppositeLinear F T v := by
  have h2 : (u+v)^2=u^2+v^2 := by
    change (u+v)^(2^1)=u^(2^1)+v^(2^1)
    rw [add_pow_char_pow]
  simp only [oppositeLinear,map_add,h2]
  ring

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_diagonal_pairs [Fintype K] [DecidableEq K] (F : K →+* K) (T : K) :
    (oppositeCrossPairs F T T 0).card=Fintype.card K*
      (Finset.univ.filter (fun u : K => oppositeLinear F T u=0)).card := by
  classical
  let H := Finset.univ.filter (fun u : K => oppositeLinear F T u=0)
  let f := fun p : K×K => (p.1,p.1+p.2)
  have hi : Function.Injective f := by
    intro p r e
    have h : p.1=r.1 := congrArg Prod.fst e
    apply Prod.ext h
    have hh : p.1+p.2=r.1+r.2 := congrArg Prod.snd e
    rw [h] at hh
    exact add_left_cancel hh
  have he : oppositeCrossPairs F T T 0=((Finset.univ : Finset K)×ˢH).image f := by
    ext p
    obtain ⟨u,v⟩ := p
    simp only [oppositeCrossPairs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_product]
    constructor
    · intro h
      exact ⟨(u,u+v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(opposite_linear_add F T u v).trans h⟩,
        Prod.ext rfl (CharTwo.add_cancel_left u v)⟩
    · rintro ⟨⟨a,h⟩,hh,he⟩
      have hu : a=u := congrArg Prod.fst he
      have hv : a+h=v := congrArg Prod.snd he
      have hz := (Finset.mem_filter.mp hh).2
      change oppositeLinear F T h=0 at hz
      rw [←hu,←hv,opposite_linear_add,hz,add_zero,CharTwo.add_self_eq_zero]
  rw [he,Finset.card_image_of_injective _ hi,Finset.card_product,Finset.card_univ]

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

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_kernel_parameter_cases [Fintype K] [DecidableEq K] (F : K →+* K) (u : K) :
    (Finset.univ.filter (fun T : K => oppositeLinear F T u=0)).card=
      if u=0 ∨ u=1 then Fintype.card K else if F u=u then 0 else 1 := by
  classical
  by_cases h01 : u=0 ∨ u=1
  · rw [if_pos h01]
    rcases h01 with rfl|rfl
    · simp [oppositeLinear]
    · simp [opposite_kernel_parameter_iff,CharTwo.add_self_eq_zero]
  rw [if_neg h01]
  by_cases hf : F u=u
  · rw [if_pos hf,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro T h
    have he := (opposite_kernel_parameter_iff F T u).mp (Finset.mem_filter.mp h).2
    rw [hf,CharTwo.add_self_eq_zero,mul_zero] at he
    have hp : u*(u+1)=0 := by linear_combination -he
    rcases mul_eq_zero.mp hp with hu|hu
    · exact h01 (Or.inl hu)
    · exact h01 (Or.inr (CharTwo.add_eq_zero.mp hu))
  · rw [if_neg hf]
    have hd : F u+u≠0 := fun e => hf (CharTwo.add_eq_zero.mp e)
    have hs : Finset.univ.filter (fun T : K => oppositeLinear F T u=0)={(F u+u^2)/(F u+u)} := by
      ext t
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,opposite_kernel_parameter_iff]
      exact (eq_div_iff hd).symm
    rw [hs,Finset.card_singleton]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_kernel_total [Fintype K] [DecidableEq K] (F : K →+* K) :
    (∑ T : K,(Finset.univ.filter (fun u : K => oppositeLinear F T u=0)).card) +
      (oppositeFixed F).card=3*Fintype.card K := by
  classical
  let H := oppositeFixed F
  let U : Finset K := {0,1}
  have hu : U.card=2 := by simp [U]
  have hmem (u : K) : u∈U ↔ u=0 ∨ u=1 := by simp [U]
  have point (u : K) :
      (Finset.univ.filter (fun T : K => oppositeLinear F T u=0)).card+
        (if u∈H then 1 else 0)=1+(if u∈U then Fintype.card K else 0) := by
    rw [opposite_kernel_parameter_cases,hmem]
    change _+(if u∈oppositeFixed F then 1 else 0)=_
    simp only [oppositeFixed,Finset.mem_filter,Finset.mem_univ,true_and]
    by_cases e : u=0 ∨ u=1
    · rcases e with rfl|rfl <;> simp
    · by_cases f : F u=u <;> simp [e,f]
  have hsum : (∑ u : K, ((Finset.univ.filter (fun T : K => oppositeLinear F T u=0)).card+
      (if u∈H then 1 else 0)))=∑ u : K, (1+(if u∈U then Fintype.card K else 0)) :=
    Finset.sum_congr rfl fun u _ => point u
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Fintype.sum_ite_mem,Fintype.sum_ite_mem] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,hu] at hsum
  have swap : (∑ T : K,(Finset.univ.filter (fun u : K => oppositeLinear F T u=0)).card)=
      ∑ u : K,(Finset.univ.filter (fun T : K => oppositeLinear F T u=0)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [swap]
  change _+H.card=_
  omega

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

noncomputable def oppositeASFiber [Fintype K] [DecidableEq K] (F : K →+* K) (a : K) : Finset K :=
  Finset.univ.filter (fun x => F x+x=a)

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_trace_coordinate_iff (F : K →+* K) (u d : K) (hd : d≠0) :
    oppositeTraceMap F (u*d+d)=oppositeTraceMap F (u*d) ↔ d*(F u+u+1)=1 := by
  rw [opposite_trace_pair_iff,map_mul]
  have hn : F d≠0 := (map_ne_zero F).mpr hd
  constructor
  · intro he
    have hh : (d*F u)*(F d)=(u*d+d+1)*F d := by simpa only [mul_assoc] using he
    have h := mul_right_cancel₀ hn hh
    linear_combination h+CharTwo.add_self_eq_zero (u*d+d)
  · intro he
    have h : d*F u=u*d+d+1 := by
      linear_combination he-CharTwo.add_self_eq_zero (u*d+d)
    rw [←mul_assoc,h]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_direction_pairs_card [Fintype K] [DecidableEq K] (F : K →+* K) :
    (oppositeDirectionPairs F).card=(Finset.univ.filter (fun u : K => F u+u+1≠0)).card := by
  classical
  let V := Finset.univ.filter (fun u : K => F u+u+1≠0)
  let delta := fun u : K => (F u+u+1)⁻¹
  let f := fun u : K => (u*delta u,u*delta u+delta u)
  have hdelta (u : K) (hu : u∈V) : delta u≠0 := inv_ne_zero (Finset.mem_filter.mp hu).2
  have hrecover (u : K) (hu : u∈V) : (f u).1/((f u).1+(f u).2)=u := by
    change u*delta u/(u*delta u+(u*delta u+delta u))=u
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add,mul_div_cancel_right₀ _ (hdelta u hu)]
  have hin : Set.InjOn f (V:Set K) := by
    intro x hx y hy he
    exact (hrecover x hx).symm.trans ((congrArg (fun p : K×K => p.1/(p.1+p.2)) he).trans (hrecover y hy))
  have hs : oppositeDirectionPairs F=V.image f := by
    ext p
    obtain ⟨T,S⟩ := p
    simp only [oppositeDirectionPairs,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨hne,he⟩
      let d := T+S
      have hd : d≠0 := fun h => hne (CharTwo.add_eq_zero.mp h)
      let u := T/d
      have hu : u*d=T := div_mul_cancel₀ T hd
      have heq : T+d=S := CharTwo.add_cancel_left T S
      have hp : d*(F u+u+1)=1 := (opposite_trace_coordinate_iff F u d hd).mp (by rw [hu,heq,he])
      have hz : F u+u+1≠0 := by intro e;rw [e,mul_zero] at hp;exact zero_ne_one hp
      have hdi : delta u=d := by
        change (F u+u+1)⁻¹=d
        apply mul_right_cancel₀ hz
        rw [inv_mul_cancel₀ hz,hp]
      refine ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,?_⟩
      change (u*delta u,u*delta u+delta u)=(T,S)
      rw [hdi,hu,heq]
    · rintro ⟨u,hu,rfl⟩
      have hd := hdelta u hu
      have hb : delta u*(F u+u+1)=1 := inv_mul_cancel₀ (Finset.mem_filter.mp hu).2
      refine ⟨?_,((opposite_trace_coordinate_iff F u (delta u) hd).mpr hb).symm⟩
      intro he
      exact hd (add_left_cancel ((add_zero (u*delta u)).trans he)).symm
  rw [hs,Finset.card_image_of_injOn hin]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_directions_plus_exception [Fintype K] [DecidableEq K] (F : K →+* K) :
    (oppositeDirectionPairs F).card+(oppositeASFiber F 1).card=Fintype.card K := by
  classical
  rw [opposite_direction_pairs_card]
  have hs : Finset.univ.filter (fun u : K => F u+u+1≠0)=
      Finset.univ.filter (fun u : K => ¬F u+u=1) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,CharTwo.add_eq_zero]
  rw [hs,Nat.add_comm]
  exact (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun u : K => F u+u=1)).trans Finset.card_univ

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_special_direction_card [Fintype K] [DecidableEq K] (F : K →+* K) (d : K)
    (hd : d≠0) (hf : F d=d) :
    ((oppositeDirectionPairs F).filter (fun p => p.1+p.2=d)).card=(oppositeASFiber F (d+1)).card := by
  classical
  let f := fun T : K => (T,T+d)
  have hi : Function.Injective f := fun x y h => congrArg Prod.fst h
  have key (T : K) : oppositeTraceMap F T=oppositeTraceMap F (T+d) ↔ F T+T=d+1 := by
    rw [eq_comm,opposite_trace_pair_iff,hf]
    constructor
    · intro e
      have hh : d*F T=d*(T+d+1) := e.trans (mul_comm _ _)
      have ht := mul_left_cancel₀ hd hh
      linear_combination ht+CharTwo.add_self_eq_zero T
    · intro e
      have ht : F T=T+d+1 := by linear_combination e-CharTwo.add_self_eq_zero T
      rw [ht,mul_comm]
  have hset : (oppositeDirectionPairs F).filter (fun p => p.1+p.2=d)=(oppositeASFiber F (d+1)).image f := by
    ext p
    obtain ⟨T,S⟩ := p
    simp only [oppositeDirectionPairs,oppositeASFiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨⟨_,hG⟩,hdif⟩
      have he : S=T+d := by linear_combination hdif-CharTwo.add_self_eq_zero T
      exact ⟨T,(key T).mp (he ▸ hG),Prod.ext rfl he.symm⟩
    · rintro ⟨x,hx,hp⟩
      have hT : x=T := congrArg Prod.fst hp
      have hS : x+d=S := congrArg Prod.snd hp
      subst T
      subst S
      refine ⟨⟨?_,(key x).mpr hx⟩,CharTwo.add_cancel_left x d⟩
      intro e
      exact hd (add_left_cancel ((add_zero x).trans e)).symm
  rw [hset,Finset.card_image_of_injective _ hi]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_sum_special_differences [Fintype K] [DecidableEq K] (F : K →+* K) (χ : K → ℤ) :
    (∑ p ∈ oppositeDirectionPairs F, if F (p.1+p.2)=p.1+p.2 then χ ((p.1+p.2)⁻¹) else 0)=
      ∑ d ∈ (oppositeFixed F).erase 0, ((oppositeASFiber F (d+1)).card : ℤ)*χ (d⁻¹) := by
  classical
  let D := oppositeDirectionPairs F
  let W := D.filter (fun p => F (p.1+p.2)=p.1+p.2)
  let H := (oppositeFixed F).erase 0
  have hm : ∀ p ∈ W,p.1+p.2∈H := by
    intro p hp
    obtain ⟨hD,hf⟩ := Finset.mem_filter.mp hp
    have he := (Finset.mem_filter.mp hD).2.1
    exact Finset.mem_erase.mpr ⟨fun z => he (CharTwo.add_eq_zero.mp z),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩⟩
  have he (d : K) (hd : d∈H) :
      (W.filter (fun p => p.1+p.2=d)).card=(oppositeASFiber F (d+1)).card := by
    obtain ⟨h0,hm'⟩ := Finset.mem_erase.mp hd
    have hf := (Finset.mem_filter.mp hm').2
    have hs : W.filter (fun p => p.1+p.2=d)=D.filter (fun p => p.1+p.2=d) := by
      ext p
      simp only [W,Finset.mem_filter]
      constructor
      · rintro ⟨⟨h,_⟩,e⟩
        exact ⟨h,e⟩
      · rintro ⟨h,e⟩
        exact ⟨⟨h,e ▸ hf⟩,e⟩
    rw [hs]
    exact opposite_special_direction_card F d h0 hf
  rw [←Finset.sum_filter]
  change (∑ p ∈ W,χ ((p.1+p.2)⁻¹))=_
  rw [←Finset.sum_fiberwise_of_maps_to' hm (fun d => χ (d⁻¹))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_const,nsmul_eq_mul,he d hd]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_as_fixed_scale (F : K →+* K) {a : K} (ha : F a=a) (ha0 : a≠0) :
    (∃ z : K,F z+z=a) ↔ ∃ u : K,F u+u=1 := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z/a,by rw [map_div₀,ha,←add_div,hz,div_self ha0]⟩
  · rintro ⟨u,hu⟩
    exact ⟨a*u,by rw [map_mul,ha,←mul_add,hu,mul_one]⟩

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_as_fiber_card [Fintype K] [DecidableEq K] (F : K →+* K) (a : K) :
    (oppositeASFiber F a).card=
      if ∃ z : K,F z+z=a then (oppositeFixed F).card else 0 := by
  classical
  split_ifs with h
  · obtain ⟨z,hz⟩ := h
    have he : oppositeASFiber F a=(oppositeFixed F).image (fun t => z+t) := by
      ext x
      simp only [oppositeASFiber,oppositeFixed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      constructor
      · intro hx
        refine ⟨x+z,?_,?_⟩
        · rw [map_add]
          linear_combination hx+hz-CharTwo.add_self_eq_zero (x+z-a)
        · linear_combination CharTwo.add_self_eq_zero z
      · rintro ⟨t,ht,rfl⟩
        rw [map_add,ht]
        linear_combination hz+CharTwo.add_self_eq_zero t
    rw [he,Finset.card_image_of_injective _ (fun x y e => add_left_cancel e)]
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h ⟨x,(Finset.mem_filter.mp hx).2⟩

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_fixed_sign_of_as_one {χ : K → ℤ} (ha : ∀ x y,χ (x+y)=χ x*χ y)
    (hs : ∀ x,χ x=1 ∨ χ x= -1) (F : K →+* K) (hf : ∀ x,χ (F x)=χ x)
    (h1 : ∃ z : K,F z+z=1) {a : K} (hfix : F a=a) (ha0 : a≠0) : χ a=1 := by
  obtain ⟨v,hv⟩ := (opposite_as_fixed_scale F hfix ha0).mpr h1
  rw [←hv,ha,hf]
  rcases hs v with h|h <;> rw [h] <;> decide

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_special_weight [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (ha : ∀ x y,χ (x+y)=χ x*χ y) (hs : ∀ x,χ x=1 ∨ χ x= -1)
    (F : K →+* K) (hf : ∀ x,χ (F x)=χ x) :
    (∑ d ∈ (oppositeFixed F).erase 0, ((oppositeASFiber F (d+1)).card:ℤ)*χ (d⁻¹))=
      if ∃ z : K,F z+z=1 then
        ((oppositeFixed F).card:ℤ)*(((oppositeFixed F).card:ℤ)-1)
      else ((oppositeFixed F).card:ℤ)*χ 1 := by
  classical
  let H := oppositeFixed F
  have h0 : (0:K)∈H := Finset.mem_filter.mpr ⟨Finset.mem_univ _,map_zero F⟩
  have hone : (1:K)∈H.erase 0 := Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_filter.mpr ⟨Finset.mem_univ _,map_one F⟩⟩
  have hcard := Finset.card_erase_add_one h0
  by_cases h1 : ∃ z : K,F z+z=1
  · rw [if_pos h1]
    have term (d : K) (hd : d∈H.erase 0) : ((oppositeASFiber F (d+1)).card:ℤ)*χ (d⁻¹)=H.card := by
      obtain ⟨hd0,hdm⟩ := Finset.mem_erase.mp hd
      have hdf : F d=d := (Finset.mem_filter.mp hdm).2
      have has : ∃ x : K,F x+x=d+1 := by
        by_cases hz : d+1=0
        · exact ⟨0,by rw [hz,map_zero,add_zero]⟩
        · exact (opposite_as_fixed_scale F (by rw [map_add,map_one,hdf]) hz).mpr h1
      rw [opposite_as_fiber_card,if_pos has,
        opposite_fixed_sign_of_as_one ha hs F hf h1 (by rw [map_inv₀,hdf]) (inv_ne_zero hd0),mul_one]
    change (∑ d∈H.erase 0, _)= _
    calc
      _=∑ _d ∈ H.erase 0,(H.card:ℤ) := Finset.sum_congr rfl term
      _=_ := by
        rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
        have he : ((H.erase 0).card:ℤ)=(H.card:ℤ)-1 := by omega
        rw [he]
  · rw [if_neg h1]
    change (∑ d∈H.erase 0, _)= _
    rw [Finset.sum_eq_single_of_mem 1 hone]
    · have has : ∃ z : K,F z+z=1+1 := ⟨0,by rw [map_zero,add_zero,CharTwo.add_self_eq_zero]⟩
      rw [opposite_as_fiber_card,if_pos has,inv_one]
    · intro d hd hne
      have hd0 : d+1≠0 := fun e => hne (CharTwo.add_eq_zero.mp e)
      have hdf : F d=d := (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).2
      have hno : ¬∃z : K,F z+z=d+1 :=
        fun e => h1 ((opposite_as_fixed_scale F (by rw [map_add,map_one,hdf]) hd0).mp e)
      rw [opposite_as_fiber_card,if_neg hno,Nat.cast_zero,zero_mul]

end

section

open scoped BigOperators
variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_coordinate_complete_moment [Fintype K] [DecidableEq K] {χ : K → ℤ}
    (h0 : χ 0=1) (ha : ∀ x y,χ (x+y)=χ x*χ y) (hs : ∀ x,χ x=1 ∨ χ x= -1)
    (ho : ∀ t : K,(∑ a : K,χ (a*t))=if t=0 then (Fintype.card K:ℤ) else 0)
    (F J : K →+* K) (hF : ∀ v : K,F v=(J v)^2)
    (hcF : ∀ v : K,χ (F v)=χ v) (hcJ : ∀ v : K,χ (J v)=χ v) (c : K) (hc : χ c= -1) :
    oppositePairMoment (oppositeCoordinateMap F c)=
      4*(Fintype.card K:ℤ)^2-
        (if ∃ z : K,F z+z=1 then
          (oppositeFixed F).card*((oppositeFixed F).card+1:ℤ)*(Fintype.card K)
        else (oppositeFixed F).card*(1+χ 1)*(Fintype.card K)) := by
  classical
  let q : ℤ := Fintype.card K
  let H : ℤ := (oppositeFixed F).card
  let D := oppositeDirectionPairs F
  let ker := fun T : K => (Finset.univ.filter (fun u : K => oppositeLinear F T u=0)).card
  let W := fun p : K×K => if F (p.1+p.2)=p.1+p.2 then χ ((p.1+p.2)⁻¹) else 0
  let phi := oppositeCoordinateMap F c
  have row (T S : K) : (∑ u : K,∑ v : K,if phi (T,u)=phi (S,v) then (1:ℤ) else 0)=
       (if T=S then q*(ker T:ℤ) else 0)+(if (T,S)∈D then q*(1-W (T,S)) else 0) := by
    rw [opposite_coordinate_pair_sum]
    by_cases he : T=S
    · subst S
      have hnot : (T,T)∉D := by simp [D,oppositeDirectionPairs]
      rw [if_pos rfl,if_pos rfl,if_neg hnot,add_zero,CharTwo.add_self_eq_zero,
        zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero,opposite_diagonal_pairs,Nat.cast_mul]
    · by_cases hG : oppositeTraceMap F T=oppositeTraceMap F S
      · have hm : (T,S)∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hG⟩
        rw [if_pos hG,if_neg he,zero_add,if_pos hm]
        have hd : T+S≠0 := fun h => he (CharTwo.add_eq_zero.mp h)
        have hh := opposite_cross_offset_exact h0 ha ho F J hF hcF hcJ T (T+S) c hc hd
          (show oppositeTraceMap F (T+(T+S))=oppositeTraceMap F T by rw [CharTwo.add_cancel_left,hG])
        rw [CharTwo.add_cancel_left] at hh
        exact hh
      · have hnot : (T,S)∉D := fun h => hG (Finset.mem_filter.mp h).2.2
        rw [if_neg hG,if_neg he,if_neg hnot,add_zero]
  have hdSum : (∑ T : K,∑ S : K, (if T=S then q*(ker T:ℤ) else 0))=q*(3*q-H) := by
    have hk := opposite_kernel_total F
    have hk' : (∑ T : K,(ker T:ℤ))+H=3*q := by
      exact_mod_cast hk
    calc
      _=∑ T : K,q*(ker T:ℤ) := by simp
      _=q*(∑ T : K,(ker T:ℤ)) := (Finset.mul_sum _ _ _).symm
      _=_ := by linear_combination q*hk'
  have hoSum : (∑ T : K,∑ S : K, if (T,S)∈D then q*(1-W (T,S)) else 0)=
      q*((D.card:ℤ)-∑ p∈D,W p) := calc
    _=∑ p : K×K, if p∈D then q*(1-W p) else 0 := (Fintype.sum_prod_type _).symm
    _=∑ p∈D,q*(1-W p) := Fintype.sum_ite_mem _ _
    _=_ := by rw [←Finset.mul_sum,Finset.sum_sub_distrib];simp
  have hsum : oppositePairMoment phi=q*(3*q-H)+q*((D.card:ℤ)-∑ p∈D,W p) := calc
    _=∑ T : K,∑ u : K,∑ S : K,∑ v : K, if phi (T,u)=phi (S,v) then 1 else 0 := by
      simp only [oppositePairMoment,Fintype.sum_prod_type]
    _=∑ T : K,∑ S : K,∑ u : K,∑ v : K, if phi (T,u)=phi (S,v) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      exact Finset.sum_comm
    _=_ := by simp_rw [row,Finset.sum_add_distrib];rw [hdSum,hoSum]
  have hds := opposite_directions_plus_exception F
  have hds' : (D.card:ℤ)+(oppositeASFiber F 1).card=q := by exact_mod_cast hds
  have hw : (∑ p∈D,W p)=if ∃ z : K,F z+z=1 then H*(H-1) else H*χ 1 :=
    (opposite_sum_special_differences F χ).trans (opposite_special_weight ha hs F hcF)
  rw [hw] at hsum
  rw [opposite_as_fiber_card] at hds'
  change oppositePairMoment phi=4*q^2-(if ∃ z : K,F z+z=1 then H*(H+1)*q else H*(1+χ 1)*q)
  by_cases h : ∃ z : K,F z+z=1
  · rw [if_pos h] at hsum hds' ⊢
    linear_combination hsum+q*hds'
  · rw [if_neg h] at hsum hds' ⊢
    simp only [Nat.cast_zero,add_zero] at hds'
    linear_combination hsum+q*hds'

end

end MathFleet.W23.A401119

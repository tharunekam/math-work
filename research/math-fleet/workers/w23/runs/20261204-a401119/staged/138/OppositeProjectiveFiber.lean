import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.OppositeFiniteBase
import FleetResearch.W23.A401119.OppositeTraceAlgebra
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_trace_parameter_exists [Finite K] (F : K →+* K) {w : K} (hw : F (F w)≠w) :
    ∃ u d : K, w≠0 ∧ d≠0 ∧ d*(F u+u+1)=1 ∧ F u*F w=(F u+1)*w := by
  have h0 : w≠0 := by rintro rfl;exact hw (by simp)
  have h1 : F w≠w := fun e => hw ((congrArg F e).trans e)
  have hfw : F w≠0 := (map_ne_zero F).mpr h0
  have hb : F w+w≠0 := fun e => h1 (CharTwo.add_eq_zero.mp e)
  have hh : F (F w)+F w≠0 := by
    intro e
    apply hb
    apply F.injective
    simpa only [map_add,map_zero] using e
  let a := w/(F w+w)
  have ha : a*(F w+w)=w := div_mul_cancel₀ w hb
  have hac : a*F w=(a+1)*w := by linear_combination ha-CharTwo.add_self_eq_zero (a*w)
  have hn : F a+a≠1 := by
    intro h
    have he : F w*(F w+w)+w*(F (F w)+F w)=(F w+w)*(F (F w)+F w) := calc
      _=(F a+a)*((F w+w)*(F (F w)+F w)) := by
        dsimp only [a]
        rw [map_div₀,map_add]
        field_simp [hb,hh]
      _=_ := by rw [h,one_mul]
    have hbad : F w*(F (F w)-w)=0 := by linear_combination -he
    exact hw (sub_eq_zero.mp ((mul_eq_zero.mp hbad).resolve_left hfw))
  obtain ⟨u,hu⟩ := (Finite.injective_iff_surjective.mp F.injective) a
  have hp : F u+u+1≠0 := by
    intro e
    have h := congrArg F (CharTwo.add_eq_zero.mp e)
    rw [map_add,map_one,hu] at h
    exact hn h
  exact ⟨u,(F u+u+1)⁻¹,h0,inv_ne_zero hp,inv_mul_cancel₀ hp,by rwa [hu]⟩

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_trace_shift_lift (F : K →+* K) {u d v : K} (hd : d≠0) (hv : v≠0)
    (hb : d*(F u+u+1)=1) (he : F u*F v=(F u+1)*v+1) :
    oppositeTraceMap F (u*d+d/v)=oppositeTraceMap F (u*d) := by
  have h1 : F (u*v)+u*v+1=v*(F u+u+1) := by
    rw [map_mul,he]
    linear_combination CharTwo.add_self_eq_zero (1:K)
  have h2 : d/v*(F (u*v)+u*v+1)=1 := by
    rw [h1,←mul_assoc,div_mul_cancel₀ d hv,hb]
  have h3 := (opposite_trace_coordinate_iff F (u*v) (d/v) (div_ne_zero hd hv)).mpr h2
  have hx : u*v*(d/v)=u*d := by field_simp
  simpa only [hx] using h3

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem opposite_fixed_scalars_give_trace_fiber [Fintype K] [DecidableEq K]
    (F : K →+* K) (H : Finset K) (hH : ∀ z∈H,F z=z)
    (hF : ∃ w : K,F (F w)≠w) :
    ∃ b : K, H.card+1≤(Finset.univ.filter (fun T : K => oppositeTraceMap F T=b)).card := by
  classical
  obtain ⟨w,hw⟩ := hF
  obtain ⟨u,d,hw0,hd,hb,he⟩ := opposite_trace_parameter_exists F hw
  let v := fun z : K => 1+w*z
  have hlin (z : K) (hz : z∈H) : F u*F (v z)=(F u+1)*v z+1 := by
    have hf := hH z hz
    simp only [v,map_add,map_one,map_mul,hf]
    linear_combination z*he-CharTwo.add_self_eq_zero (1:K)
  have hv (z : K) (hz : z∈H) : v z≠0 := by
    intro hv0
    have hl := hlin z hz
    rw [hv0,map_zero,mul_zero,mul_zero,zero_add] at hl
    exact zero_ne_one hl
  let f := fun z : K => u*d+d*(v z)⁻¹
  have hi : Function.Injective f := by
    intro x y xy
    have hh : (v x)⁻¹=(v y)⁻¹ := mul_left_cancel₀ hd (add_left_cancel xy)
    exact mul_left_cancel₀ hw0 (add_left_cancel (inv_inj.mp hh))
  have hmem : u*d ∉ H.image f := by
    rintro h
    obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp h
    have h0 : d*(v z)⁻¹=0 := add_left_cancel (show u*d+d*(v z)⁻¹=u*d+0 by simpa only [add_zero] using heq)
    exact (mul_ne_zero hd (inv_ne_zero (hv z hz))) h0
  let b := oppositeTraceMap F (u*d)
  have hs : insert (u*d) (H.image f) ⊆ Finset.univ.filter (fun T : K => oppositeTraceMap F T=b) := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hx with rfl|hi0
    · rfl
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hi0
      change oppositeTraceMap F (u*d+d*(v z)⁻¹)=_
      simpa only [div_eq_mul_inv] using opposite_trace_shift_lift F hd (hv z hz) hb (hlin z hz)
  refine ⟨b,?_⟩
  have hh := Finset.card_le_card hs
  rwa [Finset.card_insert_of_notMem hmem,Finset.card_image_of_injective H hi] at hh

end

section

open Polynomial
open OMA.S_oeis_a401119

theorem opposite_large_trace_fiber {m k g : ℕ} (hm : 0 < m) (hg : 0 < g)
    (hgm : g ∣ m) (hgk : g ∣ k) (hn : ¬m ∣ k+k)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)] :
    ∃ b : GaloisField 2 m, 2^g+1 ≤ (Finset.univ.filter (fun T : GaloisField 2 m =>
      oppositeTraceMap (iterateFrobenius (GaloisField 2 m) 2 k) T=b)).card := by
  classical
  let _ : Fintype (GaloisField 2 g) := Fintype.ofFinite _
  obtain ⟨ι⟩ := galoisField_subfield_embeds hg.ne' hm.ne' hgm
  let H := Finset.univ.image ι
  have hH : H.card=2^g := by
    calc
      H.card=(Finset.univ : Finset (GaloisField 2 g)).card :=
        Finset.card_image_of_injective Finset.univ (show Function.Injective (fun x : GaloisField 2 g => ι x) from ι.injective)
      _=2^g := by rw [Finset.card_univ,←Nat.card_eq_fintype_card,GaloisField.card 2 g hg.ne']
  have hfix : ∀ z∈H, iterateFrobenius (GaloisField 2 m) 2 k z=z := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    change (ι x)^(2^k)=ι x
    rw [←map_pow,gold_frobenius_index_period hg,Nat.mod_eq_zero_of_dvd hgk,pow_zero,pow_one]
  obtain ⟨b,hb⟩ := opposite_fixed_scalars_give_trace_fiber _ H hfix (opposite_frobenius_twice_nonfixed hm hn)
  exact ⟨b,hH ▸ hb⟩

end

end MathFleet.W23.A401119

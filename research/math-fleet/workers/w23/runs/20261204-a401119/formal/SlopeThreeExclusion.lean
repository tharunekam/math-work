import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SlopeThreeAlgebra
import FleetResearch.W23.A401119.TraceOneImage
import FleetResearch.W23.A401119.TraceMixedPairs
import Mathlib

namespace MathFleet.W23.A401119

/-- In every positive even half-degree, the inverse-restriction slope-three
power fails differential four-uniformity in the canonical quadratic extension. -/
theorem six_le_diffUnif_q_sub_two {m : ℕ} (hm : 2≤m) (hev : Even m) :
    6≤OMA.S_oeis_a401119.diffUnif (m+m) (2^m-2) := by
  classical
  let K:=GaloisField 2 m
  let L:=GaloisField 2 (m+m)
  have hm0 : m≠0 := by omega
  have h2m : m+m≠0 := by omega
  obtain ⟨f⟩ : Nonempty (K →ₐ[ZMod 2] L) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [GaloisField.finrank 2 hm0,GaloisField.finrank 2 h2m]
    exact dvd_add (dvd_refl m) (dvd_refl m)
  have fixed (x : K) : (f x)^(2^m)=f x := by
    have hx : x^(2^m)=x := by
      let _ : Fintype K:=Fintype.ofFinite _
      rw [←GaloisField.card 2 m hm0,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hx]
  have trans (x : K) (hx : asTraceSum m x⁻¹=1) : asTraceSum m (f x)⁻¹=1 := calc
    asTraceSum m (f x)⁻¹ = asTraceSum m (f (x⁻¹)) := by rw [map_inv₀]
    _ = f (asTraceSum m x⁻¹) := (asTraceSum_map f.toRingHom m x⁻¹).symm
    _ = 1 := by rw [hx,map_one]
  obtain ⟨u,htu,htui⟩:=exists_mutual_trace_one hm0
  obtain ⟨a,ha0,ha1,hta,hta'⟩:=slope_three_pair_from_inversion hev htu htui
  let h:=f a
  have hf' : f (a+1)=h+1 := by rw [map_add,map_one]
  have hh0 : h≠0 := (map_ne_zero f).mpr ha0
  have hh1 : h+1≠0 := by rw [←hf'];exact (map_ne_zero f).mpr ha1
  have htr : asTraceSum m h⁻¹=1 := trans a hta
  have htr' : asTraceSum m (h+1)⁻¹=1 := by rw [←hf'];exact trans _ hta'
  have hfix : h^(2^m)=h := fixed a
  have hfix' : (h+1)^(2^m)=h+1 := by rw [add_pow_char_pow,one_pow,hfix]
  obtain ⟨w,hwc,hw1,hw⟩:=(exists_normOneCoord_iff (by omega : 0 < m) h).mpr ⟨hh0,hfix,htr⟩
  obtain ⟨v,hvc,hv1,hv⟩:=(exists_normOneCoord_iff (by omega : 0 < m) (h+1)).mpr ⟨hh1,hfix',htr'⟩
  let b:=(h^2+h)^2
  obtain ⟨hb0,hbt,hbp⟩:=slope_three_common_output hh0 hh1 htr htr'
  have hbfix : b^(2^m)=b := by
    have e:=fixed ((a^2+a)^2)
    simpa only [map_pow,map_add] using e
  obtain ⟨z,hzf,_,_,_,hzo,_⟩:=
    asInverse_fixed_pair_of_trace_zero (by omega : 0 < m) hb0 hbfix hbt
  let points : Fin 2 → L := ![w,v]
  have circ (i : Fin 2) : (points i)^(2^m+1)=1 := by fin_cases i <;> first | exact hwc | exact hvc
  have nontriv (i : Fin 2) : points i≠1 := by fin_cases i <;> first | exact hw1 | exact hv1
  have hneq : h≠h+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show h+0=h+1 by rw [add_zero];exact e))
  have sep : Function.Injective (fun i : Fin 2=>normOneCoord (points i)) := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hneq (hw.symm.trans (e.trans hv)))
    · exact False.elim (hneq (hw.symm.trans (e.symm.trans hv)))
    · rfl
  have wout : (w+w⁻¹)*(w^3+(w^3)⁻¹)=b := by
    rw [slope_three_dickson_product (normOneCircle_ne_zero hwc),hw]
  have vout : (v+v⁻¹)*(v^3+(v^3)⁻¹)=b := by
    rw [slope_three_dickson_product (normOneCircle_ne_zero hvc),hv]
    exact hbp
  have both (i : Fin 2) :
      (points i+(points i)⁻¹)*((points i)^(2*1+1)+((points i)^(2*1+1))⁻¹)=b := by
    fin_cases i <;> first | exact wout | exact vout
  have result:=mixed_base_circle_pair_bound (n:=m+m) (m:=m) (t:=1) (k:=1) (l:=2)
    hm (by decide) (fun _=>z) points b (fun _=>hzf)
    (fun i j _=>Subsingleton.elim i j) circ nontriv sep (fun _=>hzo) both
  have hd : minusNihoExponent m 1=2^m-2 := by unfold minusNihoExponent; rw [Nat.mul_one]; omega
  rw [hd] at result
  exact result

end MathFleet.W23.A401119

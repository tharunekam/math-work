import FiveDoubleCoverBase
import FiveSaturatedRelations
import Mathlib.Algebra.Polynomial.Coeff

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.IntegralTower
noncomputable section

/-- The special-fibre kernel of the actual two-coordinate chart is the
single vertical ideal (π), including scheme-theoretic multiplicities. -/
theorem double_cover_vertical_kernel {R k:Type*} [CommRing R] [CommRing k]
    (red:R→+*k) (π:R) (K:RingHom.ker red=Ideal.span {π}) (P:R[X]) :
    RingHom.ker (doubleCoverMap red P (P.map red) rfl)=
      Ideal.span {algebraMap R[X] (doubleCover P) (C π)} := by
  let f:=doubleCoverMap red P (P.map red) rfl
  let d:=algebraMap R[X] (doubleCover P) (C π)
  have hπ:red π=0:=RingHom.mem_ker.mp (by rw [K];exact Ideal.subset_span rfl)
  apply le_antisymm
  · intro z hz
    obtain ⟨hr,hi⟩:=(doubleCoverMap_kernel red P (P.map red) rfl z).mp (RingHom.mem_ker.mp hz)
    have div (W:R[X]) (h:∀n,red (W.coeff n)=0) : C π∣W :=
      (C_dvd_iff_dvd_coeff _ _).mpr (fun n=>Ideal.mem_span_singleton.mp (K ▸ RingHom.mem_ker.mpr (h n)))
    obtain ⟨a,ha⟩:=div z.re hr
    obtain ⟨b,hb⟩:=div z.im hi
    refine Ideal.mem_span_singleton.mpr ⟨(⟨a,b⟩:doubleCover P),?_⟩
    apply QuadraticAlgebra.ext
    · simpa [QuadraticAlgebra.re_mul] using ha
    · simpa [QuadraticAlgebra.im_mul] using hb
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply RingHom.mem_ker.mpr
    apply QuadraticAlgebra.ext
    · simp [doubleCoverMap,hπ]
    · simp [doubleCoverMap]

#print axioms double_cover_vertical_kernel
end
end BealCM.FiveFibre.IntegralTower

namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- Products of conjugate section-ideal pairs have the expected monic
principal projection product. The point sections may repeat. -/
theorem finite_horizontal_products {B ι:Type*} [CommRing B] [Fintype ι]
    (I J:ι→Ideal B) (t:ι→B) (h:∀i,I i*J i=Ideal.span {t i}) :
    (∏i,I i)*(∏i,J i)=Ideal.span {∏i,t i} := by
  rw [←Finset.prod_mul_distrib]
  simp_rw [h]
  exact Ideal.prod_span_singleton _ _

/-- Principal relations among horizontal divisor products descend from the
actual generic localization and specialize on the scheme-theoretic closed
fibre. The four displayed primitive reductions are precisely what rules
out extra vertical components. -/
theorem specialize_horizontal_relation {B T D:Type*} [CommRing B] [IsDomain B]
    [CommRing T] [Algebra B T] [CommRing D] [IsDomain D]
    (red:B→+*D) (π:B) [IsLocalization.Away π T] (hπ:π≠0)
    (ker:RingHom.ker red=Ideal.span {π}) (I I' J J':Ideal B) (a b g h:B)
    (pairI:I*I'=Ideal.span {a}) (pairJ:J*J'=Ideal.span {b})
    (ra:red a≠0) (rb:red b≠0) (rg:red g≠0) (rh:red h≠0)
    (generic:(Ideal.span {g}*I).map (algebraMap B T)=(Ideal.span {h}*J).map (algebraMap B T)) :
    Ideal.span {red g}*I.map red=Ideal.span {red h}*J.map red := by
  have principal (x:B) (rx:red x≠0):saturatedAt π (Ideal.span {x}):=by
    have H:=primitive_product_saturated red π x hπ ker rx (⊤:Ideal B) (fun _ _=>Submodule.mem_top)
    simpa using H
  have satI:=factor_of_saturated_principal π a (fun e=>ra (e ▸ map_zero red)) I I' pairI (principal a ra)
  have satJ:=factor_of_saturated_principal π b (fun e=>rb (e ▸ map_zero red)) J J' pairJ (principal b rb)
  have eq:=saturated_eq_of_generic_eq (S:=T) π _ _ (primitive_product_saturated red π g hπ ker rg I satI)
    (primitive_product_saturated red π h hπ ker rh J satJ) generic
  simpa only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] using congrArg (Ideal.map red) eq

#print axioms finite_horizontal_products
#print axioms specialize_horizontal_relation
end
end BealCM.FiveFibre.FormalPicard

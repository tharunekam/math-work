import FiveOddRootAlgebraization
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Ideal.Maps

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower

theorem coeff_base_divisibility {R:Type*} [CommRing R] (P U V:R[X]) :
    algebraMap R[X] (doubleCover P) U∣algebraMap R[X] (doubleCover P) V → U∣V := by
  rintro ⟨v,hv⟩
  exact ⟨v.re,by simpa [QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re hv⟩

/-- Taking the product of a horizontal ideal with its conjugate computes
the principal norm ideal of any generator of its p-th power. -/
theorem norm_principal_power {R:Type*} [CommRing R] (P H:R[X]) (I:Ideal (doubleCover P))
    (g:doubleCover P) (p:ℕ) (gen:I^p=Ideal.span {g})
    (pair:I*(I.map (starRingEnd (doubleCover P)))=Ideal.span {algebraMap R[X] (doubleCover P) H}) :
    Ideal.span {algebraMap R[X] (doubleCover P) (QuadraticAlgebra.norm g)}=
      Ideal.span {algebraMap R[X] (doubleCover P) (H^p)} := by
  have sj:(I.map (starRingEnd (doubleCover P)))^p=Ideal.span {star g}:=by
    rw [←Ideal.map_pow,gen,Ideal.map_span,Set.image_singleton,starRingEnd_apply]
  calc
    _=Ideal.span {g}*Ideal.span {star g}:=by
      rw [Ideal.span_singleton_mul_span_singleton,QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    _=(I*(I.map (starRingEnd (doubleCover P))))^p:=by rw [mul_pow,gen,sj]
    _=Ideal.span {algebraMap R[X] (doubleCover P) (H^p)}:=by rw [pair,Ideal.span_singleton_pow,map_pow]

/-- The degree of the actual norm generator survives on the closed
fibre. Monicity of the product of horizontal linear factors is enough;
no leading coefficient choice for g is assumed. -/
theorem horizontal_pole_equality {R k:Type*} [CommRing R] [IsDomain R] [CommRing k] [IsDomain k]
    (q:R→+*k) (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hq:Q.natDegree=5)
    (H:R[X]) (mon:H.Monic) (I:Ideal (doubleCover P)) (g:doubleCover P) (p:ℕ)
    (gen:I^p=Ideal.span {g})
    (pair:I*(I.map (starRingEnd (doubleCover P)))=Ideal.span {algebraMap R[X] (doubleCover P) H})
    (hg:doubleCoverMap q P Q eq g≠0) :
    pole g=pole (doubleCoverMap q P Q eq g) := by
  let N:=QuadraticAlgebra.norm g
  let r:=doubleCoverMap q P Q eq
  have e:=norm_principal_power P H I g p gen pair
  have div (U V:R[X]) (e:Ideal.span {algebraMap R[X] (doubleCover P) U}=
      Ideal.span {algebraMap R[X] (doubleCover P) V}) : U∣V:=
    coeff_base_divisibility P _ _ (Ideal.mem_span_singleton.mp
      (show algebraMap R[X] (doubleCover P) V∈Ideal.span {algebraMap R[X] (doubleCover P) U} by
        rw [e];exact Ideal.subset_span rfl))
  have lo:N∣H^p:=div _ _ e
  have hi:H^p∣N:=div _ _ e.symm
  have normmap:N.map q=QuadraticAlgebra.norm (r g):=by
    simp [N,r,QuadraticAlgebra.norm_def,doubleCoverMap,eq]
  have nz:N.map q≠0:=by rw [normmap];exact norm_nonzero Q hq (r g) hg
  have lg:N.natDegree≤(H^p).natDegree:=natDegree_le_of_dvd lo (pow_ne_zero _ mon.ne_zero)
  obtain ⟨L,hL⟩:=hi
  have rg:(H^p).natDegree≤(N.map q).natDegree:=by
    rw [←(mon.pow p).natDegree_map q]
    apply natDegree_le_of_dvd _ nz
    exact ⟨L.map q,by rw [hL,Polynomial.map_mul]⟩
  exact (show N.natDegree=(N.map q).natDegree from le_antisymm (lg.trans rg) natDegree_map_le).trans
    (congrArg Polynomial.natDegree normmap)

/-- The numerator bound used in the one-chart algebraization follows
from the ideal of the horizontal conjugate pair and the closed power
relation. -/
theorem horizontal_numerator_bound {R k:Type*} [CommRing R] [IsDomain R] [CommRing k] [IsDomain k]
    (q:R→+*k) (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hq:Q.natDegree=5)
    (H:R[X]) (mon:H.Monic) (I:Ideal (doubleCover P)) (g:doubleCover P) (p:ℕ)
    (gen:I^p=Ideal.span {g})
    (pair:I*(I.map (starRingEnd (doubleCover P)))=Ideal.span {algebraMap R[X] (doubleCover P) H})
    (hg:doubleCoverMap q P Q eq g≠0) (h:doubleCover Q) (rel:h^p=doubleCoverMap q P Q eq g) :
    pole g=p*pole h := by
  rw [horizontal_pole_equality q P Q eq hq H mon I g p gen pair hg,←rel,pole_pow]

#print axioms norm_principal_power
#print axioms horizontal_pole_equality
#print axioms horizontal_numerator_bound
end
end BealCM.FiveFibre.OddPole

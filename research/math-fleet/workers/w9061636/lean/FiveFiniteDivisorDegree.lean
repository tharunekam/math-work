import FiveGeometricDedekind
import FiveVerticalFibres
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open Polynomial

namespace BealCM.FiveFibre

def verticalNorm {k : Type*} [Field k] (c : k) : Ideal (CurveRing c)→*Ideal (CurveRing c) where
  toFun I := I*Ideal.map (verticalConjugate c) I
  map_one' := by simp
  map_mul' I J := by rw [Ideal.map_mul]; ac_rfl

private theorem factor_product_degree {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (l : Multiset (Ideal (CurveRing c))) (hm : ∀ P∈l,P.IsMaximal) :
    ∃ f : k[X], f.Monic ∧ f.natDegree=l.card ∧
      verticalNorm c l.prod=Ideal.span {algebraMap k[X] (CurveRing c) f} := by
  induction l using Multiset.induction_on with
  | empty => exact ⟨1,Polynomial.monic_one,by simp,by simp⟩
  | cons P l ih =>
    haveI : P.IsMaximal := hm P (by simp)
    obtain ⟨u,v,hv,rfl⟩ := every_maximal_is_point c P
    obtain ⟨q,hq,hd,hn⟩ := ih fun Q hQ => hm Q (by simp [hQ])
    refine ⟨(X-C u)*q,(monic_X_sub_C u).mul hq,?_,?_⟩
    · rw [natDegree_mul (monic_X_sub_C u).ne_zero hq.ne_zero,natDegree_X_sub_C,hd]
      simp [Nat.add_comm]
    · rw [Multiset.prod_cons,map_mul,hn]
      change (pointIdeal c u v*Ideal.map (verticalConjugate c) (pointIdeal c u v)) * _ = _
      rw [vertical_fibre c u v hv,Ideal.span_singleton_mul_span_singleton,map_mul,map_sub]
      rfl

private theorem poly_dvd_of_curve_dvd {k : Type*} [Field k] (c : k) {a b : k[X]}
    (h : algebraMap k[X] (CurveRing c) a ∣ algebraMap k[X] (CurveRing c) b) : a∣b := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v.re,by simpa using congrArg QuadraticAlgebra.re hv⟩

/-- The total geometric finite divisor degree of a nonzero regular function
is the degree of its quadratic polynomial norm. The proof uses actual prime
factorization and both vertical fibres, including ramified ones. -/
theorem finite_zeros_eq_norm_degree {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (a : CurveRing c) (ha : a≠0) :
    letI := geometric_curve_dedekind c
    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).card =
      (QuadraticAlgebra.norm a).natDegree := by
  haveI := geometric_curve_dedekind c
  let I : Ideal (CurveRing c) := Ideal.span {a}
  have hI : I≠⊥ := by simpa [I] using ha
  let l := UniqueFactorizationMonoid.normalizedFactors I
  obtain ⟨q,hq,hd,hn⟩ := factor_product_degree c l (by
    intro P hP
    obtain ⟨pr,le⟩ := (Ideal.mem_normalizedFactors_iff hI).mp hP
    exact pr.isMaximal (fun he => hI (le_bot_iff.mp (he ▸ le))))
  have hl : l.prod = I := Ideal.prod_normalizedFactors_eq_self hI
  rw [hl] at hn
  have hnorm : verticalNorm c I = Ideal.span
      {algebraMap k[X] (CurveRing c) (QuadraticAlgebra.norm a)} := by
    simp only [I,verticalNorm,MonoidHom.coe_mk,OneHom.coe_mk,Ideal.map_span,
      Set.image_singleton,Ideal.span_singleton_mul_span_singleton,
      QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    rfl
  have hs := hnorm.symm.trans hn
  have hleft := Ideal.subset_span (Set.mem_singleton (algebraMap k[X] (CurveRing c) (QuadraticAlgebra.norm a)))
  have hright := Ideal.subset_span (Set.mem_singleton (algebraMap k[X] (CurveRing c) q))
  have dn : q ∣ QuadraticAlgebra.norm a := poly_dvd_of_curve_dvd c
    (Ideal.mem_span_singleton.mp (hs ▸ hleft))
  have dq : QuadraticAlgebra.norm a ∣ q := poly_dvd_of_curve_dvd c
    (Ideal.mem_span_singleton.mp (hs.symm ▸ hright))
  have nd : QuadraticAlgebra.norm a ≠ 0 := fun he => ha (norm_zero_point c a he)
  rw [←hd]
  exact le_antisymm (natDegree_le_of_dvd dn nd) (natDegree_le_of_dvd dq hq.ne_zero)

#print axioms factor_product_degree
#print axioms finite_zeros_eq_norm_degree
end BealCM.FiveFibre

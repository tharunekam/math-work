import FivePointIdeal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

namespace BealCM.FiveFibre

/-- This vertical fibre identity also handles v=0, where the two point ideals
coincide. Its proof uses the actual quintic relation, with no division by v. -/
theorem vertical_pair {R : Type*} [CommRing R] (d y v : R)
    (h : (y-v)*(y+v)=d^5-d) :
    (Ideal.span {y-v} ⊔ Ideal.span {d}) * (Ideal.span {y+v} ⊔ Ideal.span {d}) = Ideal.span {d} := by
  let I : Ideal R := Ideal.span {y-v} ⊔ Ideal.span {d}
  let J : Ideal R := Ideal.span {y+v} ⊔ Ideal.span {d}
  have di : d∈I := Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have dj : d∈J := Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
  have yi : y-v∈I := Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  have yj : y+v∈J := Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
    apply sup_le
    · apply sup_le
      · rw [Ideal.span_singleton_mul_span_singleton]
        apply (Ideal.span_singleton_le_iff_mem _).mpr
        apply Ideal.mem_span_singleton.mpr
        exact ⟨d^4-1,by linear_combination h⟩
      · exact Ideal.mul_le_right
    · exact sup_le Ideal.mul_le_left Ideal.mul_le_left
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hd₂ : d*d∈I*J := Ideal.mul_mem_mul di dj
    have hd₅ : d^5∈I*J := by
      rw [show d^5=(d*d)*d^3 by ring]
      exact (I*J).mul_mem_right _ hd₂
    have hsub := (I*J).sub_mem hd₅ (Ideal.mul_mem_mul yi yj)
    rwa [h,sub_sub_cancel] at hsub

/-- The hyperelliptic involution on the actual affine coordinate ring. -/
def verticalConjugate {k : Type*} [Field k] (c : k) : CurveRing c →+* CurveRing c where
  toFun := star
  map_zero' := star_zero _
  map_one' := star_one _
  map_add' := star_add
  map_mul' a b := by simp [mul_comm]

theorem conjugate_point {k : Type*} [Field k] (c u v : k) :
    Ideal.map (verticalConjugate c) (pointIdeal c u v)=pointIdeal c u (-v) := by
  have hx : verticalConjugate c (fibreX c)=fibreX c := by ext <;> simp [verticalConjugate,fibreX,star]
  have hy : verticalConjugate c (fibreY c)= -(fibreY c) := by ext <;> simp [verticalConjugate,fibreY,star]
  have ha (a : k) : verticalConjugate c (constantMap c a)=constantMap c a := by
    ext <;> simp [verticalConjugate,constantMap,star]
  simp [pointIdeal,Ideal.map_sup,Ideal.map_span,hx,hy,ha,neg_sub,
    show -fibreY c-constantMap c v = -(fibreY c+constantMap c v) by ring]

theorem vertical_fibre {k : Type*} [Field k] [CharP k 5] (c u v : k) (he : v^2=u^5-u+c) :
    pointIdeal c u v * Ideal.map (verticalConjugate c) (pointIdeal c u v)=
      Ideal.span {fibreX c-constantMap c u} := by
  haveI : CharP (CurveRing c) 5 := charP_of_injective_ringHom (constantMap c).injective 5
  rw [conjugate_point]
  simp only [pointIdeal,map_neg,sub_neg_eq_add]
  apply vertical_pair
  have hp := congrArg (constantMap c) he
  simp only [map_pow,map_sub,map_add] at hp
  rw [sub_pow_char]
  linear_combination genuine_curve_equation c - hp

#print axioms vertical_pair
#print axioms vertical_fibre
end BealCM.FiveFibre

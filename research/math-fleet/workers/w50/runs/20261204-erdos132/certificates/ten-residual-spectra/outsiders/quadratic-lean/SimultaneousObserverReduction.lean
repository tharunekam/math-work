import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.QuadraticReduction

/-- A fixed prime of the base lifts through an integral extension. Embedding
the residue extension in one algebraically closed field keeps every relation
between the finitely many observer parameters. -/
theorem quotient_specialization {R S k : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    (I : Ideal R) [I.IsMaximal] [Field k] [IsAlgClosed k] [Algebra (R ⧸ I) k] :
    ∃ φ : S →+* k, ∀ x : R, φ (algebraMap R S x) =
      algebraMap (R ⧸ I) k (Ideal.Quotient.mk I x) := by
  classical
  obtain ⟨J,hJ,hJI⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R:=R) (S:=S) I
  letI : J.IsMaximal := hJ
  letI : J.LiesOver I := hJI
  letI : Field (R ⧸ I) := Ideal.Quotient.field I
  letI : Field (S ⧸ J) := Ideal.Quotient.field J
  let lift : (S ⧸ J) →ₐ[R ⧸ I] k := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk J),?_⟩
  intro x
  change lift (Ideal.Quotient.mk J (algebraMap R S x)) = _
  rw [←Ideal.Quotient.algebraMap_mk_of_liesOver J I x]
  exact lift.commutes (Ideal.Quotient.mk I x)

/-- A prescribed surjection to the prime field, or any other field, extends
to the entire integral model after composing with the algebraic closure. -/
theorem extend_surjection {R S F k : Type*} [CommRing R] [CommRing S] [Field F]
    [Field k] [IsAlgClosed k] [Algebra F k] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] (f : R →+* F) (surj : Function.Surjective f) :
    ∃ φ : S →+* k, ∀ x : R, φ (algebraMap R S x)=algebraMap F k (f x) := by
  classical
  let I:=RingHom.ker f
  letI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective f surj
  let e : (R ⧸ I) ≃+* F := f.quotientKerEquivOfSurjective surj
  let g : (R ⧸ I) →+* k := (algebraMap F k).comp e.toRingHom
  letI : Algebra (R ⧸ I) k := g.toAlgebra
  obtain ⟨φ,hφ⟩:=quotient_specialization (S:=S) (k:=k) I
  refine ⟨φ,fun x=>?_⟩
  rw [hφ]
  change algebraMap F k (f.quotientKerEquivOfSurjective surj (Ideal.Quotient.mk _ x))=_
  rw [RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem zmod_surjective {R : Type*} [CommRing R] {p : ℕ} [NeZero p]
    (f : R →+* ZMod p) : Function.Surjective f := by
  intro x
  refine ⟨(x.val:R),?_⟩
  simp

/-- The actual real roots are adjoined as a subalgebra of their ambient
domain. This retains algebraic dependencies among different square roots. -/
theorem simultaneous_observers {R E F k : Type*} [CommRing R] [CommRing E]
    [Algebra R E] [FaithfulSMul R E] [Field F] [Field k] [IsAlgClosed k] [Algebra F k]
    (f : R →+* F) (surj : Function.Surjective f) (w : Finset E)
    (squares : ∀ x∈w, ∃ b : R, x^2=algebraMap R E b) :
    ∃ φ : Algebra.adjoin R (w : Set E) →+* k,
      ∀ b : R, φ (algebraMap R (Algebra.adjoin R (w : Set E)) b)=algebraMap F k (f b) := by
  classical
  let S:=Algebra.adjoin R (w : Set E)
  haveI : Module.Finite R S := by
    apply Algebra.finite_adjoin_of_finite_of_isIntegral w.finite_toSet
    intro x hx
    obtain ⟨b,hb⟩:=squares x hx
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [hb]
    exact isIntegral_algebraMap
  letI : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr (by
    intro x y h
    apply (FaithfulSMul.algebraMap_injective R E)
    exact congrArg (fun v:S => (v:E)) h)
  exact extend_surjection (S:=S) f surj

/-- A listed square root and its negative exhaust any root of the same
quadratic in an ambient domain; it belongs to the finite split subfield. -/
theorem listed_root {F k : Type*} [CommRing F] [CommRing k] [IsDomain k]
    (ι : F →+* k) (c w : F) (x : k) (eq : (x-ι c)^2=ι (w^2)) :
    x=ι (c+w) ∨ x=ι (c-w) := by
  have prod : (x-ι (c+w))*(x-ι (c-w))=0 := by
    rw [map_add,map_sub]
    calc
      _ = (x-ι c)^2-(ι w)^2 := by ring
      _ = 0 := by rw [eq,map_pow,sub_self]
  rcases mul_eq_zero.mp prod with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

#print axioms quotient_specialization
#print axioms extend_surjection
#print axioms zmod_surjective
#print axioms simultaneous_observers
#print axioms listed_root
end Erdos132.QuadraticReduction

import ResidualSpecialization
import SimultaneousObserverReduction
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace Erdos132.PhysicalCoefficientOrder

/-- A characteristic-zero evaluation may have a kernel. First descend through
its actual image, so the coefficient ring used by the observers embeds in
their given physical field. -/
theorem factor_range {R E F : Type*} [CommRing R] [CommRing E] [CommRing F]
    (g : R →+* E) (f : R →+* F) (zero : ∀ a,g a=0 → f a=0) :
    ∃ φ : g.range →+* F, ∀ a,φ (g.rangeRestrict a)=f a := by
  let e:=g.rangeRestrict.quotientKerEquivOfSurjective g.rangeRestrict_surjective
  let h : R ⧸ RingHom.ker g.rangeRestrict →+* F :=
    Ideal.Quotient.lift _ f (by
      intro a ha
      apply zero
      have eq : g.rangeRestrict a=0 := RingHom.mem_ker.mp ha
      exact congrArg (fun x:g.range => (x:E)) eq)
  refine ⟨h.comp e.symm.toRingHom,?_⟩
  intro a
  change h (e.symm (g.rangeRestrict a))=f a
  rw [show e.symm (g.rangeRestrict a)=Ideal.Quotient.mk _ a from
    RingHom.quotientKerEquivOfSurjective_symm_apply g.rangeRestrict_surjective a]
  rfl

/-- Transfer integer-polynomial equalities through any common set of
denominators whose two evaluations are units. -/
theorem localized_factor {R E F L : Type*} [CommRing R] [Field E] [Field F]
    [CommRing L] [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    (g : R →+* E) (f : R →+* F) (hg : ∀ d:M,IsUnit (g d))
    (hf : ∀ d:M,IsUnit (f d)) (zero : ∀ a,g a=0 → f a=0) :
    let G : L →+* E := IsLocalization.lift hg
    let H : L →+* F := IsLocalization.lift hf
    ∃ φ : G.range →+* F, ∀ a,φ (G.rangeRestrict a)=H a := by
  apply factor_range
  intro z hz
  obtain ⟨a,b,rfl⟩:=IsLocalization.exists_mk'_eq M z
  apply (IsLocalization.lift_mk'_spec hf a 0 b).mpr
  have h:= (IsLocalization.lift_mk'_spec hg a 0 b).mp hz
  simpa only [mul_zero] using zero a (by simpa only [mul_zero] using h)

/-- Every ratio with surviving denominator is in a single concrete subring
of the physical field, carrying its prescribed split-prime evaluation. -/
theorem good_fractions {R E F : Type*} [CommRing R] [Field E] [Field F]
    (g : R →+* E) (f : R →+* F) (zero : ∀ a,g a=0 → f a=0) :
    ∃ (O : Subring E) (φ : O →+* F), ∀ a b : R, f b≠0 →
      ∃ x:O,(x:E)=g a/g b ∧ φ x=f a/f b := by
  classical
  let M:=(RingHom.ker f).primeCompl
  let L:=Localization M
  have nz (d:M) : f d≠0 := fun eq=>d.2 (RingHom.mem_ker.mpr eq)
  have ng (d:M) : g d≠0 := fun eq=>nz d (zero d eq)
  let hg : ∀ d:M, IsUnit (g d) := fun d=>isUnit_iff_ne_zero.mpr (ng d)
  let hf : ∀ d:M, IsUnit (f d) := fun d=>isUnit_iff_ne_zero.mpr (nz d)
  let G : L →+* E := IsLocalization.lift hg
  let H : L →+* F := IsLocalization.lift hf
  obtain ⟨φ,hφ⟩:=localized_factor (L:=L) M g f hg hf zero
  refine ⟨G.range,φ,?_⟩
  intro a b good
  let d : M:=⟨b,fun member=>good (RingHom.mem_ker.mp member)⟩
  let z:=IsLocalization.mk' L a d
  refine ⟨G.rangeRestrict z,?_,?_⟩
  · change G (IsLocalization.mk' L a d)=g a/g b
    apply (IsLocalization.lift_mk'_spec hg a _ d).mpr
    change g a=g b*(g a/g b)
    have hgb : g b≠0 := ng d
    field_simp [hgb]
  · rw [hφ]
    change H (IsLocalization.mk' L a d)=f a/f b
    apply (IsLocalization.lift_mk'_spec hf a _ d).mpr
    change f a=f b*(f a/f b)
    field_simp [good]

/-- Concrete coefficient ring for the original irreducible real metric
parameter and a prescribed modular root. -/
theorem split_order {F : Type*} [Field F] (p : Polynomial ℤ) (monic : p.Monic)
    (irreducible : Irreducible (p.map (algebraMap ℤ ℚ)))
    (realEval : Polynomial ℚ →+* ℝ) (finiteEval : Polynomial ℤ →+* F)
    (realRoot : realEval (p.map (algebraMap ℤ ℚ))=0) (finiteRoot : finiteEval p=0) :
    ∃ (O : Subring ℝ) (φ : O →+* F), ∀ a b : Polynomial ℤ, finiteEval b≠0 →
      ∃ x:O,(x:ℝ)=realEval (a.map (algebraMap ℤ ℚ))/realEval (b.map (algebraMap ℤ ℚ)) ∧
        φ x=finiteEval a/finiteEval b :=
  good_fractions (realEval.comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))) finiteEval
    (Erdos132.ResidualSpecialization.reduce_zero p monic irreducible
      realEval finiteEval realRoot finiteRoot)

#print axioms factor_range
#print axioms localized_factor
#print axioms good_fractions
#print axioms split_order
end Erdos132.PhysicalCoefficientOrder

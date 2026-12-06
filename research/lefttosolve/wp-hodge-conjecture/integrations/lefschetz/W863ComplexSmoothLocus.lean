import Other.AlgebraicGeometry.ComplexPointClosedPointEquiv
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Closed-point detection of smoothness for schemes locally of finite type over the complex
numbers. The criterion concerns the algebraic stalk map. Applying it to holomorphic charts
requires a separate identification between the algebraic or analytic local ring and the
holomorphic germ ring of the registered embedded manifold. -/

namespace AlgebraicGeometry.ComplexPoint

open CategoryTheory TopologicalSpace

variable (B : Over (Spec (CommRingCat.of ℂ))) [LocallyOfFiniteType B.hom]

/-- Every nonempty locally closed subset contains the underlying point of a complex point. -/
theorem exists_underlying_mem_iff (S : Set B.left) (hS : IsLocallyClosed S) :
    (∃ z : ComplexPoint B, z.underlying ∈ S) ↔ S.Nonempty := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.underlying, hz⟩
  · intro hs
    let : JacobsonSpace B.left := LocallyOfFiniteType.jacobsonSpace B.hom
    obtain ⟨y, hyS, hy⟩ := nonempty_inter_closedPoints hs hS
    let z : ComplexPoint B :=
      Over.homMk (pointOfClosedPoint B.hom y hy) (pointOfClosedPoint_comp B.hom y hy)
    have hz : z.underlying = y := pointOfClosedPoint_apply B.hom y hy (IsLocalRing.closedPoint ℂ)
    exact ⟨z, hz.symm ▸ hyS⟩

/-- All complex points in an open subset detect whether that subset is the whole scheme. -/
theorem open_eq_top_iff_complexPoints (U : Opens B.left) :
    U = ⊤ ↔ ∀ z : ComplexPoint B, z.underlying ∈ U := by
  constructor
  · rintro rfl _
    trivial
  · intro h
    apply top_unique
    intro x _
    by_contra hx
    obtain ⟨z, hz⟩ := (exists_underlying_mem_iff B (U : Set B.left)ᶜ
      U.isOpen.isClosed_compl.isLocallyClosed).mpr ⟨x, hx⟩
    exact hz (h z)

/-- A complex scheme locally of finite type is smooth precisely when the algebraic
stalk map is formally smooth at every actual complex point. -/
theorem smooth_iff_formallySmooth_on_complexPoints :
    Smooth B.hom ↔ ∀ z : ComplexPoint B, (B.hom.stalkMap z.underlying).hom.FormallySmooth :=
  (Scheme.Hom.smoothLocus_eq_top_iff (f := B.hom)).symm.trans
    (open_eq_top_iff_complexPoints B B.hom.smoothLocus)

end AlgebraicGeometry.ComplexPoint

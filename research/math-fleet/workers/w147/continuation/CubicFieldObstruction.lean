module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite

public section

namespace BSDResearch

open Polynomial

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]

/-- A root of a monic irreducible polynomial can occur only in an extension
whose dimension is at least the degree of the polynomial. -/
theorem degree_le_of_irreducible_root {p : F[X]} (hp : p.Monic)
    (hirr : Irreducible p) (x : L) (hx : aeval x p = 0) :
    p.natDegree ≤ Module.finrank F L := by
  rw [minpoly.eq_of_irreducible_of_monic hirr hx hp]
  exact minpoly.natDegree_le x

/-- If a cubic acquires a root in an extension of degree at most two,
it already has a root in the base field. The two roots may differ. -/
theorem cubic_root_in_quadratic_gives_base_root {p : F[X]} (hp : p.Monic)
    (hcubic : p.natDegree = 3) (hdim : Module.finrank F L ≤ 2)
    (x : L) (hx : aeval x p = 0) : ∃ y : F, p.IsRoot y := by
  classical
  by_contra h
  have hirr : Irreducible p :=
    irreducible_of_degree_le_three_of_not_isRoot (by simp [hcubic]) (fun y hy => h ⟨y, hy⟩)
  have hle := (degree_le_of_irreducible_root hp hirr x hx).trans hdim
  simp [hcubic] at hle

end BSDResearch

#print axioms BSDResearch.degree_le_of_irreducible_root
#print axioms BSDResearch.cubic_root_in_quadratic_gives_base_root

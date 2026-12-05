import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace Erdos132.TranslationParabola

open Finset Polynomial
open scoped Classical Polynomial

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def shift (t : ℝ) : Plane := !₂[t,t^2]

/-- The squared norm of the displaced vector after translation by (t,t²). -/
noncomputable def law (v : Plane) : ℝ[X] :=
  monomial 4 1 + monomial 2 (1+2*v 1) + monomial 1 (2*v 0) +
    monomial 0 ((v 0)^2+(v 1)^2)

theorem eval_law (v : Plane) (t : ℝ) :
    (law v).eval t = (t+v 0)^2+(t^2+v 1)^2 := by
  simp [law] <;> ring

theorem measured (a b : Plane) (t : ℝ) :
    (dist a (shift t+b))^2 = (law (b-a)).eval t := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,eval_law]
  change (a 0-(t+b 0))^2+(a 1-(t^2+b 1))^2 =
    (t+(b 0-a 0))^2+(t^2+(b 1-a 1))^2
  ring

theorem law_injective : Function.Injective law := by
  intro u v eq
  have x := congrArg (fun p : ℝ[X] => p.coeff 1) eq
  have y := congrArg (fun p : ℝ[X] => p.coeff 2) eq
  simp only [law,coeff_add,coeff_monomial] at x y
  norm_num at x y
  ext i
  fin_cases i
  · linarith only [x]
  · linarith only [y]

theorem law_ne_constant (v : Plane) (c : ℝ) : law v ≠ C c := by
  intro eq
  have fourth := congrArg (fun p : ℝ[X] => p.coeff 4) eq
  simp only [law,coeff_add,coeff_monomial,coeff_C] at fourth
  norm_num at fourth

/-- Roots of the pairwise collision polynomials and roots at the finitely
many forbidden static squared distances. -/
noncomputable def exceptions (V : Finset Plane) (D : Finset ℝ) : Finset ℝ :=
  V.biUnion fun u =>
    ((V.erase u).biUnion fun v => (law u-law v).roots.toFinset) ∪
    (D.biUnion fun c => (law u-C c).roots.toFinset)

theorem distinguish {V : Finset Plane} {D : Finset ℝ} {t : ℝ} (good : t ∉ exceptions V D)
    {u v : Plane} (hu : u ∈ V) (hv : v ∈ V) (equal : (law u).eval t=(law v).eval t) : u=v := by
  classical
  by_contra ne
  have nz : law u-law v ≠ 0 := sub_ne_zero.mpr (fun h => ne (law_injective h))
  have root : IsRoot (law u-law v) t := by simp [IsRoot,equal]
  exact good (mem_biUnion.mpr ⟨u,hu,mem_union_left _ (mem_biUnion.mpr
    ⟨v,mem_erase.mpr ⟨Ne.symm ne,hv⟩,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr root)⟩)⟩)

theorem avoid {V : Finset Plane} {D : Finset ℝ} {t : ℝ} (good : t ∉ exceptions V D)
    {u : Plane} (hu : u ∈ V) {c : ℝ} (hc : c ∈ D) : (law u).eval t ≠ c := by
  classical
  intro equal
  have nz : law u-C c ≠ 0 := sub_ne_zero.mpr (law_ne_constant u c)
  have root : IsRoot (law u-C c) t := by simp [IsRoot,equal]
  exact good (mem_biUnion.mpr ⟨u,hu,mem_union_right _ (mem_biUnion.mpr
    ⟨c,hc,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr root)⟩)⟩)

end Erdos132.TranslationParabola
#print axioms Erdos132.TranslationParabola.eval_law
#print axioms Erdos132.TranslationParabola.measured
#print axioms Erdos132.TranslationParabola.law_injective
#print axioms Erdos132.TranslationParabola.law_ne_constant
#print axioms Erdos132.TranslationParabola.distinguish
#print axioms Erdos132.TranslationParabola.avoid

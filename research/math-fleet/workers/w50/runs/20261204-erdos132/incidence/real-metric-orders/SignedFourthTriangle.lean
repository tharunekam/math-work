import SignedCanonical
import SignedEquilateral

namespace Erdos132.FourthRootTriangle
open SignedCanonical SignedKrullLevel

/-- A sixth-root equilateral ratio can reduce to a fourth root only as
minus one, and then the residue has characteristic three. -/
theorem phase_fourth {k : Type*} [Field k] (x : k) (triangle : x^2-x+1=0) (fourth : x^4=1) :
    x= -1 ∧ (3:k)=0 := by
  have cube : x^3= -1 := by linear_combination (x+1)*triangle
  have neg : x= -1 := by linear_combination x*cube-fourth
  refine ⟨neg,?_⟩
  rw [neg] at triangle
  linear_combination triangle

/-- No splitting, finiteness, or residue-coordinate simplification enters
this geometric implication. Only one actual ratio is used. -/
theorem actual {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G)
    (o a b : Plane) (sep : a≠o) (oa : dist o b=dist o a) (ab : dist a b=dist o a)
    (u : v.valuationSubring) (link : (u:ℂ)*(chart.symm a-chart.symm o)=chart.symm b-chart.symm o)
    (fourth : (red v u)^4=1) : red v u= -1 ∧ (3:Residue v)=0 := by
  let X := chart.symm a-chart.symm o
  let Y := chart.symm b-chart.symm o
  have nz : X≠0 := sub_ne_zero.mpr (chart.symm.injective.ne sep)
  have eq : ‖Y‖=‖X‖ := by
    change ‖chart.symm b-chart.symm o‖=‖chart.symm a-chart.symm o‖
    simp only [←dist_eq_norm,chart.symm.dist_map]
    exact (dist_comm b o).trans (oa.trans (dist_comm o a))
  have eq' : ‖Y-X‖=‖X‖ := by
    rw [show Y-X=chart.symm b-chart.symm a by dsimp only [X,Y]; ring]
    change ‖chart.symm b-chart.symm a‖=‖chart.symm a-chart.symm o‖
    simp only [←dist_eq_norm,chart.symm.dist_map]
    exact (dist_comm b a).trans (ab.trans (dist_comm o a))
  have integral : u^2-u+1=0 := by
    apply Subtype.ext
    change (u:ℂ)^2-(u:ℂ)+1=0
    exact SignedEquilateral.ratio_quadratic (u:ℂ) X Y nz link eq eq'
  apply phase_fourth _ _ fourth
  simpa only [map_pow,map_sub,map_add,map_one,map_zero] using congrArg (red v) integral

theorem no_equilateral {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G)
    (other : (3:Residue v)≠0) (A : Finset Plane)
    (phase : ∀o∈A,∀a∈A,a≠o→∀b∈A,dist o b=dist o a→
      ∃u : v.valuationSubring,(u:ℂ)*(chart.symm a-chart.symm o)=chart.symm b-chart.symm o ∧
        (red v u)^4=1) {o a b : Plane} (mo : o∈A) (ma : a∈A) (mb : b∈A) (sep : a≠o)
    (oa : dist o b=dist o a) : dist a b≠dist o a := by
  intro ab
  obtain ⟨u,link,root⟩ := phase o mo a ma sep b mb oa
  exact other (actual v o a b sep oa ab u link root).2

end Erdos132.FourthRootTriangle
#print axioms Erdos132.FourthRootTriangle.phase_fourth
#print axioms Erdos132.FourthRootTriangle.actual
#print axioms Erdos132.FourthRootTriangle.no_equilateral

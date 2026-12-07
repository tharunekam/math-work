import PlanarGram
import AffineGramCore
import CircleComparisonDet
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos132.CommonRadiusDirections
open Erdos132.PlanarGram (Plane)

abbrev Edge := Plane × Plane
noncomputable def X (e : Edge) : ℝ := e.1 0-e.2 0
noncomputable def Y (e : Edge) : ℝ := e.1 1-e.2 1
noncomputable def wedge (e f : Edge) : ℝ := X e*Y f-Y e*X f
noncomputable def form (a b c : ℝ) (e : Edge) : ℝ := a*(X e)^2+b*X e*Y e+c*(Y e)^2

private theorem signed (a b c d : ℝ) (norm : a^2+b^2=c^2+d^2)
    (parallel : a*d-b*c=0) : (a=c ∧ b=d) ∨ (a= -c ∧ b= -d) := by
  have lagrange : (a*c+b*d)^2+(a*d-b*c)^2=(a^2+b^2)*(c^2+d^2) := by ring
  rw [parallel,← norm] at lagrange
  have dot : (a*c+b*d)^2=(a^2+b^2)^2 := by linear_combination lagrange
  have both {x y : ℝ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
    exact ⟨sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y]),
      sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg x,sq_nonneg y])⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp dot with plus | minus
  · have h := both (x:=a-c) (y:=b-d) (by linear_combination -norm-2*plus)
    exact Or.inl ⟨sub_eq_zero.mp h.1,sub_eq_zero.mp h.2⟩
  · have h := both (x:=a+c) (y:=b+d) (by linear_combination -norm+2*minus)
    exact Or.inr ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem transverse (o a b : Plane) (ne : a≠b) (mid : o+o≠a+b)
    (distance : dist o a=dist o b) : wedge (o,a) (o,b)≠0 := by
  intro parallel
  have n := (PlanarGram.sqDist_coords o a).symm.trans
    ((congrArg (fun t : ℝ => t^2) distance).trans (PlanarGram.sqDist_coords o b))
  let u := o-a
  let v := o-b
  obtain same | opposite := signed (u 0) (u 1) (v 0) (v 1) n parallel
  · have h : u=v := by
      ext i
      fin_cases i
      · exact same.1
      · exact same.2
    exact ne (by change o-a=o-b at h; simpa using h)
  · have h : u= -v := by
      ext i
      fin_cases i
      · exact opposite.1
      · exact opposite.2
    apply mid
    calc
      o+o = (o-a)+(o-b)+(a+b) := by abel
      _ = a+b := by change o-a= -(o-b) at h; rw [h,neg_add_cancel,zero_add]

private theorem equal_energy (e f : Edge) (equal : dist e.1 e.2=dist f.1 f.2) :
    (X e)^2+(Y e)^2=(X f)^2+(Y f)^2 :=
  (PlanarGram.sqDist_coords e.1 e.2).symm.trans
    ((congrArg (fun t : ℝ => t^2) equal).trans (PlanarGram.sqDist_coords f.1 f.2))

/-- A quadratic form that agrees on three nonparallel physical displacements
of the same length is isotropic. The three edges may have a common center. -/
theorem gram_lock (e f g : Edge) (ef : dist e.1 e.2=dist f.1 f.2)
    (eg : dist e.1 e.2=dist g.1 g.2) (uv : wedge e f≠0)
    (uw : wedge e g≠0) (vw : wedge f g≠0) (a b c : ℝ)
    (qf : form a b c f=form a b c e) (qg : form a b c g=form a b c e) :
    a=c ∧ b=0 := by
  have nf := (equal_energy e f ef).symm
  have ng := (equal_energy e g eg).symm
  have independent := CircleComparisonDet.independent (fun (x y : ℝ) h => mul_eq_zero.mp h)
    (X e) (Y e) (X f) (Y f) (X g) (Y g) nf ng uv uw vw
  have row₁ := AffineGramCore.tracefree a b c (X f) (Y f) (X e) (Y e) nf qf
  have row₂ := AffineGramCore.tracefree a b c (X g) (Y g) (X e) (Y e) ng qg
  have h := AffineGramCore.two_rows a b c ((X f)^2-(X e)^2) (X f*Y f-X e*Y e)
    ((X g)^2-(X e)^2) (X g*Y g-X e*Y e) row₁ row₂
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h.1).resolve_right independent),
    (mul_eq_zero.mp h.2).resolve_right independent⟩

end Erdos132.CommonRadiusDirections

#print axioms Erdos132.CommonRadiusDirections.transverse
#print axioms Erdos132.CommonRadiusDirections.gram_lock

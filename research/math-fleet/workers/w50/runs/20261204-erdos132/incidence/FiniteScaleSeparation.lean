import PhysicalScaleSeparation
import FiniteForeignPalette

namespace Erdos132.FiniteScaleSeparation
open Erdos132.PlanarGram Erdos132.QuadraticPaletteSites Erdos132.QuadraticPalettePlane
open Erdos132.ConjugatePalettePlane Erdos132.PhysicalScaleSeparation Finset
open scoped Classical

/-- A second labelled placement that rescales marked squared lengths by h
and fixes every other squared length of the actual finite set. -/
def Comparison (A : Finset Plane) (M : Finset ℝ) (h : ℝ) : Prop :=
  ∃f : Plane→Plane, ∀e∈A.offDiag,sqDist (f e.1) (f e.2)=
    if dist e.1 e.2∈M then h*sqDist e.1 e.2 else sqDist e.1 e.2

private theorem to_model (A : Finset Plane) (M : Finset ℝ) {K : Subfield ℝ} {x : ℝ}
    (P : Model A K x) (site : P.site=Subtype.val)
    (colour : ∀i j,P.colour i j=decide (dist i.val j.val∈M)) (h : ℝ)
    (comp : Comparison A M h) : Realizes P (h*x) := by
  classical
  obtain ⟨f,rule⟩ := comp
  refine ⟨P.unit,P.unit_pos,fun i : A => f i.val,?_⟩
  intro i j
  have actual : sqDist (f i.val) (f j.val)=
      if P.colour i j then h*sqDist (P.site i) (P.site j) else sqDist (P.site i) (P.site j) := by
    by_cases same : i=j
    · subst j
      simp [sqDist]
    · have off : (i.val,j.val)∈A.offDiag :=
        mem_offDiag.mpr ⟨i.property,j.property,fun eq => same (Subtype.ext eq)⟩
      simpa only [site,colour,decide_eq_true_eq] using rule (i.val,j.val) off
  have orig := P.realized i j
  rw [lengthSq,actual]
  cases tag : P.colour i j with
  | false =>
    simpa only [tag,profile,Bool.false_eq_true,if_false,lengthSq] using orig
  | true =>
    have ground : P.unit*sqDist (P.site i) (P.site j)=x*(P.weight i j:ℝ) := by
      simpa only [tag,if_true,lengthSq] using orig
    simp only [profile,tag,if_true]
    calc
      _ = h*(P.unit*sqDist (P.site i) (P.site j)) := by ring
      _ = _ := by rw [ground]; ring

/-- On the actual finite point set the only possible positive marked-distance
multipliers are 1 and y/x, and both exist. The positive value y has trace
and norm with x in the frozen subfield. -/
theorem exactly_two (A : Finset Plane) (M : Finset ℝ) (K : Subfield ℝ) (x : ℝ)
    (size : 6≤A.card) (positive : 0<x) (outside : x∉K) (zero : (0:ℝ)∉M)
    (fixed : ∃e∈A.offDiag,dist e.1 e.2∉M) (varies : ∃e∈A.offDiag,dist e.1 e.2∈M)
    (ordinary : ∀e∈A.offDiag,dist e.1 e.2∉M→sqDist e.1 e.2∈K)
    (special : ∀e∈A.offDiag,dist e.1 e.2∈M→sqDist e.1 e.2/x∈K) :
    ∃y : ℝ,0<y ∧ y≠x ∧ x+y∈K ∧ x*y∈K ∧
      ∀h : ℝ,0<h→(Comparison A M h ↔ h=1 ∨ h=y/x) := by
  classical
  obtain ⟨P,site,colour,both,six,inj⟩ :=
    FiniteForeignPalette.model A M K x size positive zero fixed varies ordinary special
  obtain ⟨s,p,y,yp,distinct,tr,norm,covered⟩ :=
    PhysicalScaleSeparation.exactly_two P positive outside both six inj
  have one {h : ℝ} (eq : h*x=x) : h=1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (h-1)*x=0 by linear_combination eq)).resolve_right positive.ne'
  have possibilities (h : ℝ) (hp : 0<h) (hit : Comparison A M h) : h=1 ∨ h=y/x := by
    have two := (covered (h*x) (mul_pos hp positive)).mp (to_model A M P site colour h hit)
    exact two.imp one (fun eq => (eq_div_iff positive.ne').mpr eq)
  obtain ⟨h,hp,ne,f,rule⟩ := FiniteForeignPalette.measured A M K x size positive outside zero fixed varies
    ordinary special
  have actual : Comparison A M h := ⟨f,rule⟩
  have q := (possibilities h hp actual).resolve_left ne
  refine ⟨y,yp,distinct,tr.symm ▸ s.property,norm.symm ▸ p.property,?_⟩
  intro k kp
  refine ⟨possibilities k kp,?_⟩
  rintro (rfl|eq)
  · exact ⟨id,fun e _ => by simp⟩
  · exact (eq.trans q.symm).symm ▸ actual

end Erdos132.FiniteScaleSeparation
#print axioms Erdos132.FiniteScaleSeparation.exactly_two

import GramChart

namespace Erdos132.PlanarModelTransfer

open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTrilateration (Form norm distance difference gramDet)
open Erdos132.GramChart (chart solve polar physicalForm chart_distance)

noncomputable def stretch (t : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (t*q.1,t*q.2)

noncomputable def scaleForm (t : ℝ) (g : Form ℝ) : Form ℝ := ⟨t*g.xx,t*g.xy,t*g.yy⟩

theorem distance_scaled (s t : ℝ) (g : Form ℝ) (x y : ℝ × ℝ) :
    distance (scaleForm s g) (stretch t x) (stretch t y) = s*t^2*distance g x y := by
  simp only [distance,Erdos132.FieldTrilateration.norm,difference,scaleForm,stretch]
  ring

private theorem solve_axis (g : Form ℝ) (q : ℝ × ℝ) (h : gramDet g≠0) :
    solve g (g.xx*q.1+g.xy*q.2) (g.xy*q.1+g.yy*q.2) = q := by
  apply Prod.ext
  · change _ / gramDet g=q.1
    apply (div_eq_iff h).mpr
    simp only [gramDet]
    ring
  · change _ / gramDet g=q.2
    apply (div_eq_iff h).mpr
    simp only [gramDet]
    ring

/-- Extending an isometry of the finite model to coordinates for every plane
point uses just the old distance matrix and three fixed basis sites. -/
theorem transfer {ι : Type*} (q : ι → ℝ × ℝ) (p : ι → Plane) (a b c : ι)
    (g : Form ℝ) (regular : gramDet g≠0)
    (oa : q a=(0,0)) (ob : q b=(1,0)) (oc : q c=(0,1))
    (h : ∀ i j,distance g (q i) (q j)=sqDist (p i) (p j)) :
    ∃ X : Plane → ℝ × ℝ, (∀ i,X (p i)=q i) ∧
      ∀ x y,distance g (X x) (X y)=sqDist x y := by
  have first (i : ι) : polar (p a) (p b) (p i)=g.xx*(q i).1+g.xy*(q i).2 := by
    simp only [polar,←h,oa,ob,distance,Erdos132.FieldTrilateration.norm,difference]
    ring
  have second (i : ι) : polar (p a) (p c) (p i)=g.xy*(q i).1+g.yy*(q i).2 := by
    simp only [polar,←h,oa,oc,distance,Erdos132.FieldTrilateration.norm,difference]
    ring
  have formEq : physicalForm (p a) (p b) (p c)=g := by
    cases g with
    | mk xx xy yy =>
      simp only [physicalForm,first,second,ob,oc,mul_one,mul_zero,zero_add,add_zero]
  have regular' : gramDet (physicalForm (p a) (p b) (p c))≠0 := by simpa only [formEq] using regular
  refine ⟨chart (p a) (p b) (p c),?_,?_⟩
  · intro i
    rw [chart,formEq,first,second,solve_axis _ _ regular]
  · intro x y
    simpa only [formEq] using chart_distance (p a) (p b) (p c) x y regular'

end Erdos132.PlanarModelTransfer
#print axioms Erdos132.PlanarModelTransfer.distance_scaled
#print axioms Erdos132.PlanarModelTransfer.transfer

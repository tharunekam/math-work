import ConjugatePalettePlane
import QuadraticRealConjugation

namespace Erdos132.PhysicalPaletteRealization
open Erdos132.PlanarGram Erdos132.QuadraticPalettePlane Erdos132.QuadraticPaletteSites
open Erdos132.HeronFrameAlgebra Erdos132.ConjugatePalettePlane

/-- A six-site two-class model with a relatively foreign positive ratio
possesses a genuine second planar realization. Its common comparison scale
is positive, differs from one, and is used on precisely the marked edges. -/
theorem exists_comparison {ι : Type*} {K : Subfield ℝ} {x : ℝ} (M : Model ι K x)
    (pos : 0<x) (outside : x∉K) (both : ∀r,∃i j, i≠j ∧ M.colour i j≠r)
    (six : Fin 6→ι) (inj : Function.Injective six) :
    ∃h : ℝ, 0<h ∧ h≠1 ∧ ∃f : ι→Plane, ∀i j, sqDist (f i) (f j)=
      if M.colour i j then h*sqDist (M.site i) (M.site j) else sqDist (M.site i) (M.site j) := by
  obtain ⟨a,b,c,nz,eq⟩ := Erdos132.QuadraticPaletteConclusion.quadratic M pos both six inj
  obtain ⟨u,v,monic⟩ := QuadraticRealConjugation.monic outside a b c nz eq
  obtain ⟨J,inc,hx,σ,fixes,different⟩ := QuadraticRealConjugation.embedding outside u v monic
  let y := σ ⟨x,hx⟩
  obtain ⟨yp,coords,row⟩ := conjugate_realization M inc hx σ fixes pos outside both six inj
  let r := (Real.sqrt M.unit)⁻¹
  have sqrtpos : 0<Real.sqrt M.unit := Real.sqrt_pos.mpr M.unit_pos
  have cancel : r^2*M.unit=1 := by
    dsimp only [r]
    calc
      _ = (Real.sqrt M.unit)⁻¹^2 * (Real.sqrt M.unit)^2 :=
        congrArg (fun t : ℝ => (Real.sqrt M.unit)⁻¹^2*t) (Real.sq_sqrt M.unit_pos.le).symm
      _ = 1 := by rw [inv_pow]; exact inv_mul_cancel₀ (pow_ne_zero 2 sqrtpos.ne')
  let f := fun i : ι => (!₂[r*(coords i).1,r*(coords i).2] : Plane)
  have physical (i j : ι) : sqDist (f i) (f j)=r^2*profile M y i j := by
    rw [←row i j,sqDist_coords]
    change (r*(coords i).1-r*(coords j).1)^2+(r*(coords i).2-r*(coords j).2)^2=_
    unfold squared
    ring
  have hnot : y/x≠1 := by
    intro eq'
    exact different (by simpa using (div_eq_iff pos.ne').mp eq')
  refine ⟨y/x,div_pos yp pos,hnot,f,?_⟩
  intro i j
  have orig := M.realized i j
  change M.unit*sqDist (M.site i) (M.site j) = _ at orig
  rw [physical]
  cases label : M.colour i j with
  | false =>
    simp only [label,Bool.false_eq_true,if_false] at orig ⊢
    have pf : profile M y i j=(M.weight i j:ℝ) := by simp [profile,label]
    rw [pf,←orig]
    linear_combination sqDist (M.site i) (M.site j)*cancel
  | true =>
    simp only [label,if_true] at orig ⊢
    have pf : profile M y i j=y*(M.weight i j:ℝ) := by simp [profile,label]
    rw [pf]
    apply (mul_left_cancel₀ pos.ne')
    calc
      x*(r^2*(y*(M.weight i j:ℝ))) = (r^2*y)*(x*(M.weight i j:ℝ)) := by ring
      _ = y*sqDist (M.site i) (M.site j) := by
        rw [←orig]
        linear_combination (y*sqDist (M.site i) (M.site j))*cancel
      _ = x*((y/x)*sqDist (M.site i) (M.site j)) := by field_simp [pos.ne']

end Erdos132.PhysicalPaletteRealization
#print axioms Erdos132.PhysicalPaletteRealization.exists_comparison

import LongestFoldedSlope
import AffineGramTransfer
import PlanarGram

namespace Erdos132.AffineDirectionRigidity

open Finset Erdos132.PlanarGram Erdos132.GaussianDyadic
open Erdos132.AffineGramTransfer
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- An injective integer chart in which equal physical lengths determine both coordinate squares. -/
abbrev Chart (A : Finset Plane) : Prop :=
  ∃ chart : Plane → Site, Set.InjOn chart (A : Set Plane) ∧ LongestFoldedSlope.Rigid A chart

theorem irrational_rectangular (A : Finset Plane) (site : Plane → Site) (scale ratio : ℝ)
    (positive : 0<scale) (hirr : Irrational ratio)
    (metric : ∀ x∈A, ∀ y∈A, scale*(dist x y)^2=IrrationalAspect.form ratio (site x) (site y)) :
    Chart A := by
  refine ⟨site,?_,?_⟩
  · intro x hx y hy eq
    have id := metric x hx y hy
    rw [eq] at id
    have origin : IrrationalAspect.form ratio (site y) (site y)=0 := by
      simp [IrrationalAspect.form,IrrationalAspect.firstSquare,IrrationalAspect.secondSquare]
    have square := (mul_eq_zero.mp (id.trans origin)).resolve_left positive.ne'
    exact dist_eq_zero.mp (by nlinarith only [square,sq_nonneg (dist x y)])
  · intro e he f hf same
    obtain ⟨ea,eb,_⟩ := mem_offDiag.mp he
    obtain ⟨fa,fb,_⟩ := mem_offDiag.mp hf
    apply IrrationalAspect.recover_squares hirr
    rw [←metric e.1 ea e.2 eb,←metric f.1 fa f.2 fb,same]

private theorem parallel_squares (a b c : ℝ) (x y : Site) (parallel : det x y=0)
    (eq : quad a b c x=quad a b c y) (nz : quad a b c x≠0) :
    x.1^2=y.1^2 ∧ x.2^2=y.2^2 := by
  have zero : (det x y:ℝ)=0 := by exact_mod_cast parallel
  have first : quad a b c x*(y.1:ℝ)^2-quad a b c y*(x.1:ℝ)^2=
      -((det x y:ℝ))*(b*x.1*y.1+c*(x.1*y.2+x.2*y.1)) := by
    simp only [quad,det,Int.cast_sub,Int.cast_mul]; ring
  have second : quad a b c x*(y.2:ℝ)^2-quad a b c y*(x.2:ℝ)^2=
      (det x y:ℝ)*(a*(x.1*y.2+x.2*y.1)+b*x.2*y.2) := by
    simp only [quad,det,Int.cast_sub,Int.cast_mul]; ring
  rw [zero,neg_zero,zero_mul,←eq] at first
  rw [zero,zero_mul,←eq] at second
  exact ⟨by exact_mod_cast (mul_left_cancel₀ nz (sub_eq_zero.mp first)).symm,
    by exact_mod_cast (mul_left_cancel₀ nz (sub_eq_zero.mp second)).symm⟩

/-- Existence of a rigid chart for every noncommensurate positive binary Gram lattice.
The chart is integral and may differ from the incoming site map. -/
theorem incommensurate (A : Finset Plane) (site : Plane → Site)
    (a b c scale : ℝ) (positive : 0<scale) (shape : noncommensurate a b c)
    (definite : ∀ z : Site, z≠(0,0) → 0<quad a b c z)
    (metric : ∀ x∈A, ∀ y∈A, scale*(dist x y)^2=quad a b c (diff (site x) (site y))) :
    Chart A := by
  classical
  by_cases collision : ∃ p q : Site, quad a b c p=quad a b c q ∧ det p q≠0
  · obtain ⟨p,q,heq,hdet⟩ := collision
    let u := sum p q
    let v := diff p q
    have nz : det u v≠0 := by
      change det (sum p q) (diff p q)≠0
      rw [diagonal_det]
      exact mul_ne_zero (by decide) hdet
    have orth : twiceInner a b c u v=0 := by
      rw [show twiceInner a b c u v=_ from polarize a b c p q,heq,sub_self,mul_zero]
    have unz : u≠(0,0) := by
      intro z; apply nz; simp [z,det]
    obtain ⟨irr,scale_pos,identity⟩ := scale_and_ratio a b c u v nz orth (definite u unz) shape
    apply irrational_rectangular A (fun x => transform u v (site x))
      (((det u v:ℝ)^2 / quad a b c u)*scale) _ (mul_pos scale_pos positive) irr
    intro x hx y hy
    rw [mul_assoc,metric x hx y hy,identity,transformed_form]
  · refine ⟨site,?_,?_⟩
    · intro x hx y hy eq
      have id := metric x hx y hy
      rw [eq] at id
      have zero : quad a b c (diff (site y) (site y))=0 := by simp [diff,quad]
      have dis := (mul_eq_zero.mp (id.trans zero)).resolve_left positive.ne'
      exact dist_eq_zero.mp (by nlinarith only [dis,sq_nonneg (dist x y)])
    · intro e he f hf hd
      obtain ⟨ea,eb,en⟩ := mem_offDiag.mp he
      obtain ⟨fa,fb,_⟩ := mem_offDiag.mp hf
      let x := diff (site e.1) (site e.2)
      let y := diff (site f.1) (site f.2)
      have eq : quad a b c x=quad a b c y :=
        (metric _ ea _ eb).symm.trans ((congrArg (fun t : ℝ => scale*t^2) hd).trans (metric _ fa _ fb))
      have nz : quad a b c x≠0 := by
        rw [show quad a b c x=_ from (metric _ ea _ eb).symm]
        exact mul_ne_zero positive.ne' (pow_ne_zero _ (dist_ne_zero.mpr en))
      exact parallel_squares a b c x y (by by_contra nonparallel; exact collision ⟨x,y,eq,nonparallel⟩) eq nz

end Erdos132.AffineDirectionRigidity

#print axioms Erdos132.AffineDirectionRigidity.irrational_rectangular
#print axioms Erdos132.AffineDirectionRigidity.incommensurate

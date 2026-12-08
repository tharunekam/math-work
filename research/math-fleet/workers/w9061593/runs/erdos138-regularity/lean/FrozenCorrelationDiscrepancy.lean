import Mathlib

/-! A correlation with a unit phase passes to ordinary signed discrepancy
on the original pieces of any complete refinement on which the phase is
nearly constant. The explicit error is weighted by the actual site mass. -/

namespace OMA.FrozenDiscrepancy
open Finset
open scoped BigOperators

/-- The error depends on the actual balanced weights and the actual
pointwise diameter, including zeros on clipped parts. -/
theorem frozen_cell {X:Type*} [Fintype X] (f:X→ℝ) (p:X→ℂ)
    (w:ℂ) (unit:‖w‖=1) :
    ‖∑ x,(f x:ℂ)*p x‖ ≤ |∑ x,f x| + ∑ x,|f x|*‖p x-w‖ := by
  classical
  have algebra : (∑ x,(f x:ℂ)*p x)=
      ((∑ x,f x:ℝ):ℂ)*w+∑ x,(f x:ℂ)*(p x-w) := by
    push_cast
    rw [sum_mul,←sum_add_distrib]
    exact sum_congr rfl (fun x _=>by ring)
  rw [algebra]
  calc
    _ ≤ ‖((∑ x,f x:ℝ):ℂ)*w‖+‖∑ x,(f x:ℂ)*(p x-w)‖ := norm_add_le _ _
    _ ≤ ‖((∑ x,f x:ℝ):ℂ)*w‖+∑ x,‖(f x:ℂ)*(p x-w)‖ :=
      add_le_add_left (norm_sum_le _ _) _
    _ = _ := by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,unit,mul_one]

/-- One correlation survives the complete subdivision, with error at
most the tolerance times the original number of sites. -/
theorem frozen_refinement {X I:Type*} [Fintype X] [Fintype I]
    {Y:I→Type*} [∀ i,Fintype (Y i)] (cover:(Σ i,Y i)≃X)
    (f:X→ℝ) (cap:∀ x,|f x|≤1) (p:X→ℂ) (w:I→ℂ) (unit:∀ i,‖w i‖=1)
    {ε:ℝ} (_eps:0≤ε) (osc:∀ i (y:Y i),‖p (cover ⟨i,y⟩)-w i‖≤ε) :
    ‖∑ x,(f x:ℂ)*p x‖ ≤
      (∑ i,|∑ y:Y i,f (cover ⟨i,y⟩)|)+ε*(Fintype.card X:ℝ) := by
  classical
  have collapse {A:Type*} [AddCommMonoid A] (g:X→A) :
      (∑ x,g x) = ∑ i,∑ y:Y i,g (cover ⟨i,y⟩) := by
    rw [←Fintype.sum_sigma]
    exact (Equiv.sum_comp cover g).symm
  have size : (∑ i,(Fintype.card (Y i):ℝ))=(Fintype.card X:ℝ) := by
    simpa using (collapse (fun _=>(1:ℝ))).symm
  have per (i:I) :
      ‖∑ y:Y i,(f (cover ⟨i,y⟩):ℂ)*p (cover ⟨i,y⟩)‖ ≤
        |∑ y:Y i,f (cover ⟨i,y⟩)|+ε*(Fintype.card (Y i):ℝ) := by
    apply (frozen_cell (fun y:Y i=>f (cover ⟨i,y⟩))
      (fun y:Y i=>p (cover ⟨i,y⟩)) (w i) (unit i)).trans
    apply add_le_add_left
    calc
      _ ≤ ∑ _y:Y i,ε := by
        apply sum_le_sum
        intro y _
        exact (mul_le_mul (cap _) (osc i y) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
      _ = _ := by simp [mul_comm]
  rw [collapse (fun x=>(f x:ℂ)*p x)]
  calc
    _ ≤ ∑ i,‖∑ y:Y i,(f (cover ⟨i,y⟩):ℂ)*p (cover ⟨i,y⟩)‖ := norm_sum_le _ _
    _ ≤ ∑ i,(|∑ y:Y i,f (cover ⟨i,y⟩)|+ε*(Fintype.card (Y i):ℝ)) :=
      sum_le_sum (fun i _=>per i)
    _ = _ := by rw [sum_add_distrib,←mul_sum,size]

/-- Summed absolute correlations on many original windows give summed
absolute discrepancy on their disjoint frozen refinements. -/
theorem frozen_window_family {W:Type*} [Fintype W]
    {X I:W→Type*} [∀ a,Fintype (X a)] [∀ a,Fintype (I a)]
    {Y:(a:W)→I a→Type*} [∀ a i,Fintype (Y a i)]
    (cover:∀ a,(Σ i,Y a i)≃X a) (f:∀ a,X a→ℝ) (cap:∀ a x,|f a x|≤1)
    (p:∀ a,X a→ℂ) (w:∀ a,I a→ℂ) (unit:∀ a i,‖w a i‖=1)
    {ε λ:ℝ} (eps:0≤ε)
    (osc:∀ a i (y:Y a i),‖p a (cover a ⟨i,y⟩)-w a i‖≤ε)
    (bias:λ≤∑ a,‖∑ x,(f a x:ℂ)*p a x‖) :
    λ-ε*(∑ a,(Fintype.card (X a):ℝ)) ≤
      ∑ a,∑ i,|∑ y:Y a i,f a (cover a ⟨i,y⟩)| := by
  classical
  have h := bias.trans (sum_le_sum (s:=univ) (fun a _=>
    frozen_refinement (cover a) (f a) (cap a) (p a) (w a) (unit a) eps (osc a)))
  rw [sum_add_distrib,←mul_sum] at h
  linarith only [h]

end OMA.FrozenDiscrepancy

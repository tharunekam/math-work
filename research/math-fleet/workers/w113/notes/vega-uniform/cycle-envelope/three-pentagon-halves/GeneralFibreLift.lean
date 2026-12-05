import BalancedFiveCollapse

open scoped BigOperators
namespace VegaFibreLift
open VegaBalancedCollapse
noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

/-- The set of all real unordered energies of feasible mass-m selectors. -/
def feasibleEnergies {T : Type*} [Fintype T] (A : T → T → Prop) [DecidableRel A]
    (w : T → ℝ) (m : ℝ) : Set ℝ :=
  {z | ∃ x : T → ℝ, (∀ v, 0≤x v ∧ x v≤w v) ∧
    (∑ v,x v)=m ∧ VegaTransport.form A x x/2=z}

/-- Mass-proportional lifting has value zero on a zero-mass fibre. -/
def conditionalLift (f : V → I) (w : V → ℝ) (y : I → ℝ) (v : V) : ℝ :=
  (y (f v) / fiber f w (f v)) * w v

private theorem fiber_nonneg (f : V → I) {x : V → ℝ} (nonneg : ∀ v,0≤x v) (i : I) :
    0 ≤ fiber f x i := by
  unfold fiber
  apply Finset.sum_nonneg
  intro v _
  by_cases h : f v=i <;> simp [h,nonneg v]

private theorem fiber_mono (f : V → I) {x w : V → ℝ} (le : ∀ v,x v≤w v) (i : I) :
    fiber f x i ≤ fiber f w i := by
  unfold fiber
  apply Finset.sum_le_sum
  intro v _
  by_cases h : f v=i <;> simp [h,le v]

private theorem capacity_active {x w : V → ℝ} (box : ∀ v,0≤x v ∧ x v≤w v)
    {v : V} (active : x v≠0) : w v≠0 :=
  (lt_of_lt_of_le (lt_of_le_of_ne (box v).1 (Ne.symm active)) (box v).2).ne'

/-- Both the positive and zero fibre cases recover the given quotient vector. -/
theorem project_conditional_lift (f : V → I) (w : V → ℝ) (y : I → ℝ)
    (box : ∀ i,0≤y i ∧ y i≤fiber f w i) :
    fiber f (conditionalLift f w y) = y := by
  funext i
  calc
    _ = (y i/fiber f w i)*fiber f w i := by
      unfold fiber
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : f v=i <;> simp [conditionalLift,fiber,h]
    _ = y i := by
      by_cases zero : fiber f w i=0
      · have yzero : y i=0 := le_antisymm ((box i).2.trans_eq zero) (box i).1
        simp only [zero,yzero,zero_div,zero_mul]
      · exact div_mul_cancel₀ (y i) zero

theorem conditional_lift_box (f : V → I) (w : V → ℝ) (y : I → ℝ)
    (nonneg : ∀ v,0≤w v) (box : ∀ i,0≤y i ∧ y i≤fiber f w i) (v : V) :
    0≤conditionalLift f w y v ∧ conditionalLift f w y v≤w v := by
  let i := f v
  have pos := fiber_nonneg f nonneg i
  have lo : 0≤y i/fiber f w i := div_nonneg (box i).1 pos
  have hi : y i/fiber f w i≤1 := by
    by_cases zero : fiber f w i=0
    · simp [zero]
    · exact (div_le_one (lt_of_le_of_ne pos (Ne.symm zero))).mpr (box i).2
  exact ⟨mul_nonneg lo (nonneg v), by
    simpa only [conditionalLift,i,one_mul] using mul_le_mul_of_nonneg_right hi (nonneg v)⟩

/-- Project every original feasible selector and lift every quotient selector.
The equality covers all attainable energy values at any target mass. No class
must be nonempty or have positive total weight. -/
theorem feasible_energy_sets (f : V → I) (A : V → V → Prop) [DecidableRel A]
    (B : I → I → Prop) [DecidableRel B] (w : V → ℝ) (m : ℝ)
    (nonneg : ∀ v,0≤w v)
    (edges : ∀ v q, w v≠0 → w q≠0 → (A v q ↔ B (f v) (f q))) :
    feasibleEnergies A w m = feasibleEnergies B (fiber f w) m := by
  ext energy
  constructor
  · rintro ⟨x,box,hm,value⟩
    have eq := form_fiber f A B x x (fun v q hv hq =>
      edges v q (capacity_active box hv) (capacity_active box hq))
    refine ⟨fiber f x,fun i => ⟨fiber_nonneg f (fun v => (box v).1) i,
      fiber_mono f (fun v => (box v).2) i⟩,(fiber_mass f x).trans hm,?_⟩
    rw [← eq]
    exact value
  · rintro ⟨y,box,hm,value⟩
    let x := conditionalLift f w y
    have fit : ∀ v,0≤x v ∧ x v≤w v := conditional_lift_box f w y nonneg box
    have proj : fiber f x=y := project_conditional_lift f w y box
    have eq := form_fiber f A B x x (fun v q hv hq =>
      edges v q (capacity_active fit hv) (capacity_active fit hq))
    refine ⟨x,fit,?_,?_⟩
    · rw [← fiber_mass f x,proj]
      exact hm
    · rw [eq,proj]
      exact value

end
end VegaFibreLift
#print axioms VegaFibreLift.project_conditional_lift
#print axioms VegaFibreLift.conditional_lift_box
#print axioms VegaFibreLift.feasible_energy_sets

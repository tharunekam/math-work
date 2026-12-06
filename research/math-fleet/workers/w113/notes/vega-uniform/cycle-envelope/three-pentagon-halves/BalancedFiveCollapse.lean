import Transport
import C5Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace VegaBalancedCollapse
noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

/-- Total weight in a class of a map between finite vertex sets. -/
def fiber (f : V → I) (x : V → ℝ) (i : I) : ℝ :=
  ∑ v, if f v=i then x v else 0

theorem fiber_test (f : V → I) (x : V → ℝ) (g : I → ℝ) :
    (∑ i, fiber f x i*g i) = ∑ v, x v*g (f v) := by
  classical
  simp only [fiber, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = ∑ i, if f v=i then x v*g (f v) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : f v=i
      · subst i; simp
      · simp [h]
    _ = _ := by simp

theorem fiber_mass (f : V → I) (x : V → ℝ) : ∑ i, fiber f x i = ∑ v,x v := by
  simpa only [mul_one] using fiber_test f x (fun _ => 1)

private theorem form_as_sum {T : Type*} [Fintype T] (A : T → T → Prop) [DecidableRel A]
    (x y : T → ℝ) :
    VegaTransport.form A x y = ∑ v, x v*(∑ w,y w*(if A v w then 1 else 0)) := by
  unfold VegaTransport.form
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases edge : A v w <;> simp [edge]

/-- For an arbitrary finite quotient graph, summing along classes preserves
the mixed energy when the two active supports see exactly the quotient adjacency. -/
theorem form_fiber (f : V → I) (A : V → V → Prop) [DecidableRel A]
    (B : I → I → Prop) [DecidableRel B] (x y : V → ℝ)
    (edges : ∀ v w, x v≠0 → y w≠0 → (A v w ↔ B (f v) (f w))) :
    VegaTransport.form A x y = VegaTransport.form B (fiber f x) (fiber f y) := by
  rw [form_as_sum A, form_as_sum B, fiber_test f x]
  apply Finset.sum_congr rfl
  intro v _
  by_cases xv : x v=0
  · simp [xv]
  rw [fiber_test f y]
  apply congrArg (fun q : ℝ => x v*q)
  apply Finset.sum_congr rfl
  intro w _
  by_cases yw : y w=0
  · simp [yw]
  simp only [edges v w xv yw]

def cycleAdj (i j : Fin 5) : Prop :=
  (i.val+1)%5 = j.val ∨ (j.val+1)%5 = i.val
instance : DecidableRel cycleAdj := fun i j => by unfold cycleAdj; infer_instance

private theorem sum_five (f : Fin 5 → ℝ) :
    (∑ i,f i) = f 0+f 1+f 2+f 3+f 4 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc] <;> rfl

theorem cycle_energy (x : Fin 5 → ℝ) :
    VegaTransport.form cycleAdj x x/2 =
      x 0*x 1+x 1*x 2+x 2*x 3+x 3*x 4+x 4*x 0 := by
  unfold VegaTransport.form
  simp only [sum_five,
    if_neg (by decide : ¬ cycleAdj 0 0),
    if_pos (by decide : cycleAdj 0 1),
    if_neg (by decide : ¬ cycleAdj 0 2),
    if_neg (by decide : ¬ cycleAdj 0 3),
    if_pos (by decide : cycleAdj 0 4),
    if_pos (by decide : cycleAdj 1 0),
    if_neg (by decide : ¬ cycleAdj 1 1),
    if_pos (by decide : cycleAdj 1 2),
    if_neg (by decide : ¬ cycleAdj 1 3),
    if_neg (by decide : ¬ cycleAdj 1 4),
    if_neg (by decide : ¬ cycleAdj 2 0),
    if_pos (by decide : cycleAdj 2 1),
    if_neg (by decide : ¬ cycleAdj 2 2),
    if_pos (by decide : cycleAdj 2 3),
    if_neg (by decide : ¬ cycleAdj 2 4),
    if_neg (by decide : ¬ cycleAdj 3 0),
    if_neg (by decide : ¬ cycleAdj 3 1),
    if_pos (by decide : cycleAdj 3 2),
    if_neg (by decide : ¬ cycleAdj 3 3),
    if_pos (by decide : cycleAdj 3 4),
    if_pos (by decide : cycleAdj 4 0),
    if_neg (by decide : ¬ cycleAdj 4 1),
    if_neg (by decide : ¬ cycleAdj 4 2),
    if_pos (by decide : cycleAdj 4 3),
    if_neg (by decide : ¬ cycleAdj 4 4)]
  ring

private theorem projected_box (f : V → Fin 5) (w x : V → ℝ)
    (box : ∀ v, 0 ≤ x v ∧ x v ≤ w v) (balance : ∀ i, fiber f w i = 1/5) (i : Fin 5) :
    0 ≤ fiber f x i ∧ fiber f x i ≤ 1/5 := by
  constructor
  · unfold fiber
    exact Finset.sum_nonneg fun v _ => by
      by_cases h : f v=i <;> simp [h,(box v).1]
  · rw [← balance i]
    unfold fiber
    apply Finset.sum_le_sum
    intro v _
    by_cases h : f v=i <;> simp [h,(box v).2]

private theorem from_capacity {w x : V → ℝ} (box : ∀ v, 0≤x v ∧ x v≤w v)
    (v : V) (hx : x v≠0) : w v≠0 := by
  have pos : 0<x v := lt_of_le_of_ne (box v).1 (Ne.symm hx)
  exact (lt_of_lt_of_le pos (box v).2).ne'

/-- Every real half on a balanced five-cycle blow-up has unordered original
energy at least 1/50. No adjacency condition is required off the capacity support. -/
theorem half_lower (f : V → Fin 5) (A : V → V → Prop) [DecidableRel A]
    (w x : V → ℝ) (balance : ∀ i, fiber f w i = 1/5)
    (edges : ∀ v q, w v≠0 → w q≠0 → (A v q ↔ cycleAdj (f v) (f q)))
    (box : ∀ v, 0≤x v ∧ x v≤w v) (mass : ∑ v,x v=1/2) :
    1/50 ≤ VegaTransport.form A x x/2 := by
  have eq := form_fiber f A cycleAdj x x (fun v q hv hq =>
    edges v q (from_capacity box v hv) (from_capacity box q hq))
  rw [eq,cycle_energy]
  have sm : (∑ i, fiber f x i) = 1/2 := (fiber_mass f x).trans mass
  rw [sum_five] at sm
  exact VegaC00Sharp.balanced_cycle_half_lower _ _ _ _ _
    (projected_box f w x box balance 0) (projected_box f w x box balance 1)
    (projected_box f w x box balance 2) (projected_box f w x box balance 3)
    (projected_box f w x box balance 4) sm

/-- Distribute a quotient allocation in proportion to capacity inside each class. -/
def lift (f : V → Fin 5) (w : V → ℝ) (y : Fin 5 → ℝ) (v : V) : ℝ :=
  (5*y (f v))*w v

theorem fiber_lift (f : V → Fin 5) (w : V → ℝ) (y : Fin 5 → ℝ)
    (balance : ∀ i, fiber f w i = 1/5) : fiber f (lift f w y) = y := by
  funext i
  calc
    _ = (5*y i)*fiber f w i := by
      unfold fiber
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : f v=i <;> simp [lift,h]
    _ = _ := by rw [balance]; ring

theorem lift_half (f : V → Fin 5) (A : V → V → Prop) [DecidableRel A]
    (w : V → ℝ) (y : Fin 5 → ℝ) (nonneg : ∀ v, 0≤w v)
    (balance : ∀ i, fiber f w i = 1/5)
    (edges : ∀ v q, w v≠0 → w q≠0 → (A v q ↔ cycleAdj (f v) (f q)))
    (box : ∀ i, 0≤y i ∧ y i≤1/5) (mass : ∑ i,y i=1/2) :
    (∀ v,0≤lift f w y v ∧ lift f w y v≤w v) ∧
      (∑ v,lift f w y v)=1/2 ∧ VegaTransport.form A (lift f w y) (lift f w y) =
        VegaTransport.form cycleAdj y y := by
  have fit (v : V) : 0≤lift f w y v ∧ lift f w y v≤w v := by
    have lo : 0≤5*y (f v) := mul_nonneg (by norm_num) (box _).1
    have hi : 5*y (f v)≤1 := by linarith only [(box (f v)).2]
    exact ⟨mul_nonneg lo (nonneg v), by
      simpa only [lift,one_mul] using mul_le_mul_of_nonneg_right hi (nonneg v)⟩
  have fibers := fiber_lift f w y balance
  refine ⟨fit, ?_, ?_⟩
  · rw [← fiber_mass f (lift f w y),fibers]
    exact mass
  · rw [form_fiber f A cycleAdj (lift f w y) (lift f w y)
      (fun v q hv hq => edges v q (from_capacity fit v hv) (from_capacity fit q hq)),fibers]

/-- The lower bound is attained on every balanced five-cycle blow-up. -/
theorem half_attained (f : V → Fin 5) (A : V → V → Prop) [DecidableRel A]
    (w : V → ℝ) (nonneg : ∀ v, 0≤w v) (balance : ∀ i, fiber f w i=1/5)
    (edges : ∀ v q, w v≠0 → w q≠0 → (A v q ↔ cycleAdj (f v) (f q))) :
    ∃ x : V → ℝ, (∀ v,0≤x v ∧ x v≤w v) ∧ (∑ v,x v)=1/2 ∧
      VegaTransport.form A x x/2 = 1/50 := by
  let y : Fin 5 → ℝ := fun i =>
    if i.val = 4 then 1/10 else if i.val = 0 ∨ i.val = 2 then 1/5 else 0
  have y0 : y 0 = 1/5 := rfl
  have y1 : y 1 = 0 := rfl
  have y2 : y 2 = 1/5 := rfl
  have y3 : y 3 = 0 := rfl
  have y4 : y 4 = 1/10 := rfl
  have box (i : Fin 5) : 0≤y i ∧ y i≤1/5 := by
    by_cases h : i.val = 4 <;> by_cases k : i.val = 0 ∨ i.val = 2 <;> norm_num [y, h, k]
  have mass : (∑ i,y i)=1/2 := by
    rw [sum_five, y0, y1, y2, y3, y4] <;> norm_num
  obtain ⟨fit,hm,cost⟩ := lift_half f A w y nonneg balance edges box mass
  refine ⟨lift f w y,fit,hm,?_⟩
  rw [cost, cycle_energy, y0, y1, y2, y3, y4] <;> norm_num

/-- The exact minimum over all real halves, including attainment. -/
theorem minimum_unordered (f : V → Fin 5) (A : V → V → Prop) [DecidableRel A]
    (w : V → ℝ) (nonneg : ∀ v, 0≤w v) (balance : ∀ i, fiber f w i=1/5)
    (edges : ∀ v q, w v≠0 → w q≠0 → (A v q ↔ cycleAdj (f v) (f q))) :
    IsLeast {z : ℝ | ∃ x : V → ℝ, (∀ v,0≤x v ∧ x v≤w v) ∧
      (∑ v,x v)=1/2 ∧ VegaTransport.form A x x/2=z} (1/50) := by
  refine ⟨half_attained f A w nonneg balance edges, ?_⟩
  rintro z ⟨x,box,mass,eq⟩
  rw [← eq]
  exact half_lower f A w x balance edges box mass

end
end VegaBalancedCollapse
#print axioms VegaBalancedCollapse.form_fiber
#print axioms VegaBalancedCollapse.half_lower
#print axioms VegaBalancedCollapse.lift_half
#print axioms VegaBalancedCollapse.half_attained
#print axioms VegaBalancedCollapse.minimum_unordered

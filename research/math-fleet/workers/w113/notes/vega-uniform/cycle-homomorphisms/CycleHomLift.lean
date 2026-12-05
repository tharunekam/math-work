import GeneralFibreLift

open scoped BigOperators

namespace VegaHomLift
open VegaBalancedCollapse VegaFibreLift

noncomputable section

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq I]

private theorem active {w x : V → ℝ} (box : ∀ v, 0 ≤ x v ∧ x v ≤ w v)
    {a : V} (h : x a ≠ 0) : w a ≠ 0 := by
  exact (lt_of_lt_of_le (lt_of_le_of_ne (box a).1 h.symm) (box a).2).ne'

private theorem term_le (f : V → I) (A : V → V → Prop) [DecidableRel A]
    (B : I → I → Prop) [DecidableRel B] (x : V → ℝ) (nonneg : ∀ a, 0 ≤ x a)
    (hom : ∀ a b, x a ≠ 0 → x b ≠ 0 → A a b → B (f a) (f b)) (a b : V) :
    (if A a b then x a * x b else 0) ≤
    (if B (f a) (f b) then x a * x b else 0) := by
  by_cases za : x a = 0
  · simp [za]
  by_cases zb : x b = 0
  · simp [zb]
  by_cases e : A a b
  · simp [e, hom a b za zb e]
  · by_cases edge : B (f a) (f b) <;> simp [e, edge, mul_nonneg (nonneg a) (nonneg b)]

/-- A homomorphism on the positive support can only increase the ordered
quadratic form after the selected masses are projected to the classes. -/
theorem form_le (f : V → I) (A : V → V → Prop) [DecidableRel A]
    (B : I → I → Prop) [DecidableRel B] (x : V → ℝ) (nonneg : ∀ a, 0 ≤ x a)
    (hom : ∀ a b, x a ≠ 0 → x b ≠ 0 → A a b → B (f a) (f b)) :
    VegaTransport.form A x x ≤ VegaTransport.form B (fiber f x) (fiber f x) := by
  calc
    _ ≤ VegaTransport.form (fun a b => B (f a) (f b)) x x := by
      unfold VegaTransport.form
      apply Finset.sum_le_sum
      intro a _
      exact Finset.sum_le_sum fun b _ => term_le f A B x nonneg hom a b
    _ = _ := form_fiber f (fun a b => B (f a) (f b)) B x x (fun _ _ _ _ => Iff.rfl)

/-- Any quotient selector, at any mass, has a feasible original lift with
at most its unordered quotient energy, including when some classes have zero mass. -/
theorem lift_le (f : V → I) (A : V → V → Prop) [DecidableRel A]
    (B : I → I → Prop) [DecidableRel B] (w : V → ℝ) (nonneg : ∀ a, 0 ≤ w a)
    (hom : ∀ a b, w a ≠ 0 → w b ≠ 0 → A a b → B (f a) (f b))
    (y : I → ℝ) (box : ∀ i, 0 ≤ y i ∧ y i ≤ fiber f w i) (m : ℝ) (mass : (∑ i, y i) = m) :
    (∀ v, 0 ≤ conditionalLift f w y v ∧ conditionalLift f w y v ≤ w v) ∧
    (∑ v, conditionalLift f w y v) = m ∧
    VegaTransport.form A (conditionalLift f w y) (conditionalLift f w y) / 2 ≤
      VegaTransport.form B y y / 2 := by
  let x := conditionalLift f w y
  have fit : ∀ v, 0 ≤ x v ∧ x v ≤ w v := conditional_lift_box f w y nonneg box
  have proj : fiber f x = y := project_conditional_lift f w y box
  have cost := form_le f A B x (fun v => (fit v).1)
    (fun a b ha hb => hom a b (active fit ha) (active fit hb))
  rw [proj] at cost
  refine ⟨fit, ?_, ?_⟩
  · change (∑ v, x v) = m
    rw [← fiber_mass f x, proj]
    exact mass
  · change VegaTransport.form A x x / 2 ≤ VegaTransport.form B y y / 2
    linarith only [cost]

private def spike {T : Type*} [DecidableEq T] (v q : T) (t : ℝ) (a b : T) : ℝ :=
  if a = v ∧ b = q then t else 0

private theorem sum_spike {T : Type*} [Fintype T] [DecidableEq T] (v q : T) (t : ℝ) :
    (∑ a, ∑ b, spike v q t a b) = t := by
  calc
    _ = ∑ a, if a = v then t else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : a = v <;> simp [spike, h]
    _ = _ := by simp

/-- Both directed contributions of one omitted undirected edge are visible in
the exact difference from the complete pullback relation. -/
theorem form_le_sub_pair (f : V → I) (A : V → V → Prop) [DecidableRel A]
    (B : I → I → Prop) [DecidableRel B] (x : V → ℝ) (nonneg : ∀ a, 0 ≤ x a)
    (hom : ∀ a b, x a ≠ 0 → x b ≠ 0 → A a b → B (f a) (f b))
    {v q : V} (distinct : v ≠ q) (edge : B (f v) (f q)) (back : B (f q) (f v))
    (absent : ¬ A v q) (absentBack : ¬ A q v) :
    VegaTransport.form A x x + x v * x q + x q * x v ≤
      VegaTransport.form B (fiber f x) (fiber f x) := by
  letI : DecidableEq V := Classical.decEq V
  have point (a b : V) :
      (if A a b then x a*x b else 0) + spike v q (x v*x q) a b +
          spike q v (x q*x v) a b ≤
        (if B (f a) (f b) then x a*x b else 0) := by
    by_cases h : a = v ∧ b = q
    · rcases h with ⟨rfl, rfl⟩
      simp [spike, distinct, distinct.symm, absent, edge]
    by_cases g : a = q ∧ b = v
    · rcases g with ⟨rfl, rfl⟩
      simp [spike, distinct, distinct.symm, absentBack, back]
    simpa only [spike, if_neg h, if_neg g, add_zero] using term_le f A B x nonneg hom a b
  have sums := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => point a b))
  simp only [Finset.sum_add_distrib, sum_spike] at sums
  calc
    _ ≤ VegaTransport.form (fun a b => B (f a) (f b)) x x := sums
    _ = _ := form_fiber f (fun a b => B (f a) (f b)) B x x (fun _ _ _ _ => Iff.rfl)

private def template (i j k : Fin 5) : ℝ :=
  if k = i then 1/5 else if k = j then 1/10
    else if ¬ cycleAdj k i ∧ ¬ cycleAdj k j then 1/5 else 0

private theorem template_box (i j k : Fin 5) :
    0 ≤ template i j k ∧ template i j k ≤ 1/5 := by
  by_cases a : k = i <;> by_cases b : k = j <;>
    by_cases c : ¬ cycleAdj k i ∧ ¬ cycleAdj k j <;> norm_num [template, a, b, c]

private theorem template_data (i j : Fin 5) (adj : cycleAdj i j) :
    template i j i = 1/5 ∧ template i j j = 1/10 ∧
      (∑ k, template i j k) = 1/2 ∧
      VegaTransport.form cycleAdj (template i j) (template i j) / 2 = 1/50 := by
  rw [cycle_energy]
  fin_cases i <;> fin_cases j <;>
    norm_num [template, cycleAdj, Fin.sum_univ_succ] at adj ⊢

private theorem cycle_ne (i j : Fin 5) (adj : cycleAdj i j) : i ≠ j := by
  intro heq
  subst j
  fin_cases i <;> norm_num [cycleAdj] at adj

/-- For five balanced homomorphic classes, every omitted edge between adjacent
classes gives an original half with an explicit product saving. -/
theorem balanced_missing_edge (f : V → Fin 5) (A : V → V → Prop) [DecidableRel A]
    (w : V → ℝ) (nonneg : ∀ v, 0 ≤ w v) (balance : ∀ i, fiber f w i = 1/5)
    (hom : ∀ a b, w a ≠ 0 → w b ≠ 0 → A a b → cycleAdj (f a) (f b))
    (symA : ∀ {a b}, A a b → A b a) {v q : V}
    (adj : cycleAdj (f v) (f q)) (missing : ¬ A v q) :
    ∃ x : V → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ w a) ∧ (∑ a, x a) = 1/2 ∧
      VegaTransport.form A x x / 2 ≤ 1/50 - w v * w q / 2 := by
  let y := template (f v) (f q)
  let x := conditionalLift f w y
  obtain ⟨full, half, mass, energy⟩ := template_data _ _ adj
  have box : ∀ i, 0 ≤ y i ∧ y i ≤ fiber f w i := by
    intro i
    rw [balance]
    exact template_box _ _ _
  have fit : ∀ a, 0 ≤ x a ∧ x a ≤ w a := conditional_lift_box f w y nonneg box
  have proj : fiber f x = y := project_conditional_lift f w y box
  have xmass : (∑ a, x a) = 1/2 := by
    rw [← fiber_mass f x, proj]
    exact mass
  have xv : x v = w v := by
    change (template (f v) (f q) (f v) / fiber f w (f v)) * w v = w v
    rw [full, balance]
    ring
  have xq : x q = w q / 2 := by
    change (template (f v) (f q) (f q) / fiber f w (f q)) * w q = w q / 2
    rw [half, balance]
    ring
  have distinct : v ≠ q := fun eq => cycle_ne _ _ adj (congrArg f eq)
  have reverse : cycleAdj (f q) (f v) := adj.elim Or.inr Or.inl
  have bound := form_le_sub_pair f A cycleAdj x (fun a => (fit a).1)
    (fun a b ha hb => hom a b (active fit ha) (active fit hb)) distinct adj reverse
    missing (fun e => missing (symA e))
  rw [proj, xv, xq] at bound
  change VegaTransport.form cycleAdj y y / 2 = 1/50 at energy
  refine ⟨x, fit, xmass, ?_⟩
  nlinarith only [bound, energy]

theorem balanced_missing_edge_strict (f : V → Fin 5) (A : V → V → Prop) [DecidableRel A]
    (w : V → ℝ) (nonneg : ∀ v, 0 ≤ w v) (balance : ∀ i, fiber f w i = 1/5)
    (hom : ∀ a b, w a ≠ 0 → w b ≠ 0 → A a b → cycleAdj (f a) (f b))
    (symA : ∀ {a b}, A a b → A b a) {v q : V}
    (adj : cycleAdj (f v) (f q)) (missing : ¬ A v q) (pv : 0 < w v) (pq : 0 < w q) :
    ∃ x : V → ℝ, (∀ a, 0 ≤ x a ∧ x a ≤ w a) ∧ (∑ a, x a) = 1/2 ∧
      VegaTransport.form A x x / 2 < 1/50 := by
  obtain ⟨x, box, mass, bound⟩ := balanced_missing_edge f A w nonneg balance hom symA adj missing
  refine ⟨x, box, mass, ?_⟩
  linarith only [bound, mul_pos pv pq]

end
end VegaHomLift
#print axioms VegaHomLift.form_le
#print axioms VegaHomLift.lift_le
#print axioms VegaHomLift.form_le_sub_pair
#print axioms VegaHomLift.balanced_missing_edge
#print axioms VegaHomLift.balanced_missing_edge_strict

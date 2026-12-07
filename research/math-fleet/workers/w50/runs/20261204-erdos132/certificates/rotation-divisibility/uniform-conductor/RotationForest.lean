import SpecializedDiameter

namespace Erdos132.RotationForest

open DiameterArc Finset
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- If an internal maximum has excessive original multiplicity, at least
one copy of that same distance must join two different blocks. -/
theorem crossing_copy {ι : Type*} (A : Finset Plane) (tag : Plane → ι)
    (d : ℝ) (pos : 0 < d)
    (upper : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → dist x y ≤ d)
    (abundant : A.card < pairMultiplicity A d) :
    ∃ x ∈ A, ∃ y ∈ A, dist x y = d ∧ tag x ≠ tag y := by
  classical
  by_contra! no
  have confined (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A)
      (eq : dist x y = d) : tag x = tag y ∧ dist (id x) (id y) = d :=
    ⟨no x hx y hy eq,eq⟩
  have bound := SpecializedDiameter.transferred_bound A tag id d d pos
    (fun _ _ _ _ _ e => e) upper confined
  omega

/-- The size of all representations in a forest after b new joins, each
copied from one path in the old forest. -/
theorem batch_cost {T S b C : ℕ} (old : S ≤ T) (path : C ≤ T) :
    S + b*C ≤ (1+b)*T := by
  calc
    S+b*C ≤ T+b*T := Nat.add_le_add old (Nat.mul_le_mul_left b path)
    _ = (1+b)*T := by ring

/-- Balancing two integer stage costs, keeping their sum fixed. -/
theorem balance {a b : ℕ} (h : a ≤ b) : (1+a)*(2+b) ≤ (2+a)*(1+b) := by
  nlinarith

/-- A coarse bound that does not require an explicit stage count. -/
theorem product_bound (B : List ℕ) : (B.map (fun b => 1+b)).prod ≤ 2^B.sum := by
  induction B with
  | nil => simp
  | cons k B ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    apply Nat.mul_le_mul _ ih
    induction k with
    | zero => decide
    | succ t h =>
      rw [pow_succ]
      omega

/-- A sum of at most L unit rotations has norm at most L. -/
theorem norm_word (xs : List ℂ) (unit : ∀ z ∈ xs, ‖z‖=1) :
    ‖xs.sum‖ ≤ (xs.length : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have one := unit x (by simp)
    have tail := ih (fun z hz => unit z (by simp [hz]))
    simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    calc
      ‖x+xs.sum‖ ≤ ‖x‖+‖xs.sum‖ := norm_add_le _ _
      _ ≤ xs.length+1 := by linarith

#print axioms crossing_copy
#print axioms batch_cost
#print axioms balance
#print axioms product_bound
#print axioms norm_word

end Erdos132.RotationForest

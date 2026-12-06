import Lean

namespace MO515077.RectangularProfile

/-- The closed vertex profile of the marked modular group, as used in BilateralProfile. -/
def leftProfile (i : Nat) : Nat :=
  if i < 3 then ([0,4,6] : List Nat).getD i 0
  else ([8,10,11,12] : List Nat).getD ((i-3)%4) 0 + 6*((i-3)/4)

def generalWeights : List Nat := [9,9,6,7,6,7,9,0,5,6,0,0,9,3,0,0]
def exposedWeights : List Nat :=
  [27,27,20,27,16,26,27,13,20,27,0,18,16,16,27,12,
   3,24,0,0,27,4,0,0,16,27,0,0,4,16,0,0]

/-- Scaled allocation to the right and left neighborhoods of a uniform prefix. -/
def prefix (weights : List Nat) (scale num den i : Nat) : Nat :=
  let f := leftProfile i
  num*(weights.take i).sum + den*(scale*f-(weights.take f).sum)

def generalPrefix (i : Nat) : Nat := prefix generalWeights 9 3 2 i
def exposedPrefix (i : Nat) : Nat := prefix exposedWeights 27 7 4 i

theorem general_table :
    ((List.range 17).all fun i => decide (181*(18*i) ≤ 90*generalPrefix i)) = true := by decide
theorem exposed_table :
    ((List.range 33).all fun i => decide (1733*(108*i) ≤ 864*exposedPrefix i)) = true := by decide

theorem general_cut (i : Nat) (bound : i ≤ 16) :
    181*(18*i) ≤ 90*generalPrefix i := by
  have h := general_table
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i (by omega)

theorem exposed_cut (i : Nat) (bound : i ≤ 32) :
    1733*(108*i) ≤ 864*exposedPrefix i := by
  have h := exposed_table
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i (by omega)

/-- The multiplicity of each prefix is unrestricted. These are the successive
differences of the sorted physical fiber sizes. -/
def total (rate : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i,m)::rest => m*rate i + total rate rest

theorem extend_all (K : Nat) (a b : Nat → Nat) (h : ∀ i, i ≤ K → a i ≤ b i)
    (xs : List (Nat × Nat)) (bounded : ∀ x ∈ xs, x.1 ≤ K) :
    total a xs ≤ total b xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    obtain ⟨i,m⟩ := x
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left m (h i (bounded (i,m) (by simp)))
    · apply ih
      intro y hy
      exact bounded y (by simp [hy])

theorem general_all (xs : List (Nat × Nat)) (bounded : ∀ x ∈ xs, x.1 ≤ 16) :
    total (fun i => 181*(18*i)) xs ≤ total (fun i => 90*generalPrefix i) xs :=
  extend_all 16 _ _ general_cut xs bounded

theorem exposed_all (xs : List (Nat × Nat)) (bounded : ∀ x ∈ xs, x.1 ≤ 32) :
    total (fun i => 1733*(108*i)) xs ≤ total (fun i => 864*exposedPrefix i) xs :=
  extend_all 32 _ _ exposed_cut xs bounded

#print axioms general_all
#print axioms exposed_all

end MO515077.RectangularProfile

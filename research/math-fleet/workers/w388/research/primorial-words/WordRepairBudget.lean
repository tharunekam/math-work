prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace WordRepairBudget

/-- Positions are distinct even when several positions incur the same cost. -/
def subsetCosts : List Nat → Nat → List Nat
  | [], 0 => [0]
  | [], _ + 1 => []
  | _ :: _, 0 => [0]
  | x :: xs, k + 1 => subsetCosts xs (k + 1) ++ (subsetCosts xs k).map (x + ·)

def ways : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => ways n (k + 1) + ways n k

@[simp] private theorem ways_zero (n : Nat) : ways n 0 = 1 := by
  cases n <;> rfl

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => x + mass xs

def expensive (threshold : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if threshold ≤ x then 1 else 0) + expensive threshold xs

private theorem mass_append (xs ys : List Nat) :
    mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Nat.add_assoc]

private theorem mass_add (x : Nat) (xs : List Nat) :
    mass (xs.map (x + ·)) = xs.length * x + mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons y ys ih =>
    simp [mass, ih, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem subset_number (xs : List Nat) (k : Nat) :
    (subsetCosts xs k).length = ways xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [subsetCosts, ways, ih]

/-- The exact without-replacement incidence sum. Each fixed site occurs in
the same number of subsets as there are k-selections from the other sites. -/
theorem subset_mass (w : Nat) (ws : List Nat) (k : Nat) :
    mass (subsetCosts (w :: ws) (k + 1)) =
      ways ws.length k * (w + mass ws) := by
  induction ws generalizing w k with
  | nil =>
    cases k with
    | zero => simp [subsetCosts, mass]
    | succ k => simp [subsetCosts, ways, mass]
  | cons y ys ih =>
    change mass (subsetCosts (y :: ys) (k + 1) ++ (subsetCosts (y :: ys) k).map (w + ·)) = _
    rw [mass_append, mass_add, subset_number, ih]
    cases k with
    | zero =>
      simp [subsetCosts, mass, Nat.add_left_comm, Nat.add_comm]
    | succ k =>
      rw [ih]
      simp [ways, mass, Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem markov (threshold : Nat) (costs : List Nat) :
    threshold * expensive threshold costs ≤ mass costs := by
  induction costs with
  | nil => simp [expensive, mass]
  | cons x xs ih =>
    by_cases h : threshold ≤ x
    · simp only [expensive, if_pos h, Nat.mul_add, Nat.mul_one, mass]
      exact Nat.add_le_add h ih
    · simp only [expensive, if_neg h, Nat.zero_add, mass]
      omega

/-- A uniform budget certificate for all k+1-subsets at one fixed phase. -/
theorem exceptional_selections (w : Nat) (ws : List Nat) (k threshold : Nat) :
    threshold * expensive threshold (subsetCosts (w :: ws) (k + 1)) ≤
      ways ws.length k * (w + mass ws) := by
  rw [← subset_mass w ws k]
  exact markov threshold _

#print axioms subset_number
#print axioms subset_mass
#print axioms exceptional_selections

end WordRepairBudget

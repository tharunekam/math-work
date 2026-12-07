module
prelude
public import LinearCollisionPruning
public import Init.RCases
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.LinearCollisionPruning

theorem population_mono (s : Nat → Bool) {u v : Nat} (h : u ≤ v) :
    population s u ≤ population s v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    change population s u ≤ population s _ + _
    omega

/-- Consecutive values of any strictly increasing integer grid bracket each
integer after its first value. -/
theorem grid_bracket (grid : Nat → Nat) (inc : ∀ k, grid k < grid (k+1))
    (n : Nat) : grid 0 ≤ n → ∃ k, grid k ≤ n ∧ n < grid (k+1) := by
  induction n with
  | zero =>
    intro h
    exact ⟨0,h,by have h0 := inc 0; omega⟩
  | succ n ih =>
    intro h
    cases Nat.lt_or_ge n (grid 0) with
    | inl early => exact ⟨0,h,by have h0 := inc 0; omega⟩
    | inr late =>
      obtain ⟨k,lo,hi⟩ := ih late
      cases Nat.lt_or_ge (n+1) (grid (k+1)) with
      | inl before => exact ⟨k,by omega,before⟩
      | inr after => exact ⟨k+1,after,by have next := inc (k+1); omega⟩

/-- Two sufficient finite-count estimates at a cutoff imply that at least
one out of 2Q ranks has survived there. All inequalities are integral. -/
theorem grid_point (F : Family) (s : Nat → Bool) (Q n : Nat)
    (selected : 7*n ≤ (8*Q)*population s n)
    (activated : (8*Q)*prefixSum (triggered F s) n ≤ 3*n) :
    n ≤ (2*Q)*population (kept F s) n := by
  have cap := Nat.mul_le_mul_left (8*Q) (prefix_bound F s n)
  simp only [Nat.mul_add, Nat.mul_assoc] at cap selected activated ⊢
  omega

/-- One selection satisfying the two estimates on a grid with successive
ratio at most M yields lower density 1/(2MQ) at every subsequent prefix. -/
theorem prefix_quota (F : Family) (s : Nat → Bool) (Q M : Nat)
    (grid : Nat → Nat) (inc : ∀ k, grid k < grid (k+1))
    (room : ∀ k, grid (k+1) ≤ M * grid k)
    (selected : ∀ k, 7*grid k ≤ (8*Q)*population s (grid k))
    (activated : ∀ k, (8*Q)*prefixSum (triggered F s) (grid k) ≤ 3*grid k)
    (n : Nat) (large : grid 0 ≤ n) :
    n ≤ (M*(2*Q))*population (kept F s) n := by
  obtain ⟨k,lo,hi⟩ := grid_bracket grid inc n large
  have base := grid_point F s Q (grid k) (selected k) (activated k)
  have grow := Nat.mul_le_mul_left (2*Q) (population_mono (kept F s) lo)
  calc
    n ≤ grid (k+1) := Nat.le_of_lt hi
    _ ≤ M * grid k := room k
    _ ≤ M * ((2*Q)*population (kept F s) n) :=
      Nat.mul_le_mul_left M (Nat.le_trans base grow)
    _ = (M*(2*Q))*population (kept F s) n := (Nat.mul_assoc _ _ _).symm

end Erdos41.LinearCollisionPruning

#print axioms Erdos41.LinearCollisionPruning.grid_point
#print axioms Erdos41.LinearCollisionPruning.prefix_quota

import W390Representatives

/-! Weighted transversal counting for edits between vertex classes. -/

namespace W390WeightedTransversals

open W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-- Number of ordered choices of one vertex from each specified class. -/
def weight (c : V → I) (S : Finset I) : ℕ := ∏ i ∈ S, Fintype.card (Fiber c i)

/-- Members of a family that use each vertex class at most once. -/
noncomputable def crossing (c : V → I) (D : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact D.filter (fun e => Set.InjOn c (↑e : Set V))

/-- Sum the class-size weights of the members of D contained in a transversal. -/
noncomputable def weightedSlice (c : V → I) (D : Finset (Finset V)) (r : Choice c) : ℕ := by
  classical
  exact ∑ e ∈ D, if r ∈ containing c e then weight c (e.image c) else 0

/-- In the sum over all transversals every crossing member contributes once
per transversal on average, and members with repeated classes contribute zero. -/
theorem sum_weightedSlice (c : V → I) (D : Finset (Finset V)) :
    (∑ r : Choice c, weightedSlice c D r) =
      (crossing c D).card * Fintype.card (Choice c) := by
  classical
  have count (e : Finset V) :
      (∑ r : Choice c, if r ∈ containing c e then weight c (e.image c) else 0) =
        if Set.InjOn c (↑e : Set V) then Fintype.card (Choice c) else 0 := by
    have filter_eq : Finset.univ.filter (fun r : Choice c => r ∈ containing c e) =
        containing c e := by ext r; simp
    rw [← Finset.sum_filter, filter_eq, Finset.sum_const, nsmul_eq_mul]
    by_cases hi : Set.InjOn c (↑e : Set V)
    · rw [if_pos hi]
      exact card_containing_mul_fibers c e hi
    · simp only [if_neg hi, card_containing_of_collision c e hi, Nat.cast_zero, zero_mul]
  unfold weightedSlice
  rw [Finset.sum_comm]
  calc
    _ = ∑ e ∈ D, if Set.InjOn c (↑e : Set V) then Fintype.card (Choice c) else 0 :=
      Finset.sum_congr rfl (fun e _ => count e)
    _ = _ := by
      unfold crossing
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]

/-- A lower bound on the weight of every transversal also bounds the total
number of crossing members of D. All vertex classes must be occupied. -/
theorem lower_of_every_transversal (c : V → I) (D : Finset (Finset V)) (L : ℕ)
    (hpos : ∀ i, 0 < Fintype.card (Fiber c i)) (h : ∀ r : Choice c, L ≤ weightedSlice c D r) :
    L ≤ (crossing c D).card := by
  classical
  have prod : L * Fintype.card (Choice c) ≤ (crossing c D).card * Fintype.card (Choice c) := by
    calc
      _ = ∑ _r : Choice c, L := by simp [mul_comm]
      _ ≤ ∑ r : Choice c, weightedSlice c D r := Finset.sum_le_sum (fun r _ => h r)
      _ = _ := sum_weightedSlice c D
  by_contra! hlt
  exact (Nat.not_lt_of_ge prod) (Nat.mul_lt_mul_of_pos_right hlt (card_choice_pos c hpos))

end W390WeightedTransversals

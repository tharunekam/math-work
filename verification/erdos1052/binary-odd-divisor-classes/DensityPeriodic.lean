import Init

namespace BinaryCofactorDensity

/-- Every complete period contains the same number of marked integers. -/
theorem marked_complete_periods (f : Nat → Bool) (P j : Nat)
    (period : ∀ n, f (n + P) = f n) :
    ((List.range (j * P)).filter f).length =
      ((List.range P).filter f).length * j := by
  have shift (k x : Nat) : f (k * P + x) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Nat.add_right_comm (k * P) P x, period, ih]
  simp only [← List.countP_eq_length_filter]
  induction j with
  | zero => simp
  | succ j ih =>
    have same : f ∘ (j * P + ·) = f := funext (shift j)
    rw [Nat.succ_mul, List.range_add, List.countP_append, List.countP_map, same,
      ih, Nat.mul_succ]

/-- Filtering a prefix by a pointwise stronger test gives at most the count
in the first period times the number of full or partial periods allowed. -/
theorem periodic_survivor_bound (f g : Nat → Bool) (P C X : Nat)
    (hP : 0 < P) (period : ∀ n, f (n + P) = f n)
    (count : ((List.range P).filter f).length = C)
    (stronger : ∀ n, g n = true → f n = true) :
    ((List.range X).filter g).length ≤ C * (X / P + 1) := by
  have bound : X ≤ (X / P + 1) * P :=
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hP).mp (Nat.lt_succ_self _))
  calc
    ((List.range X).filter g).length
        ≤ ((List.range X).filter f).length := by
          simpa only [← List.countP_eq_length_filter] using
            (List.countP_mono_left (l := List.range X) (p := g) (q := f)
              (fun n _ => stronger n))
    _ ≤ ((List.range ((X / P + 1) * P)).filter f).length := by
          exact ((List.range_sublist.mpr bound).filter f).length_le
    _ = C * (X / P + 1) := by rw [marked_complete_periods f P _ period, count]

#print axioms marked_complete_periods
#print axioms periodic_survivor_bound

end BinaryCofactorDensity

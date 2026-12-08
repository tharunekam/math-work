import BinaryOddDivisorClasses

namespace BinaryCofactorDensity

private theorem shifted_sum (f : Nat → Nat) (n : Nat) :
    rangeSum (fun x => f (1+x)) n + f 0 = rangeSum f n + f n := by
  induction n with
  | zero => simp [rangeSum]
  | succ n ih =>
    change (rangeSum (fun x => f (1+x)) n + f (1+n)) + f 0 =
      (rangeSum f n + f n) + f (n+1)
    rw [Nat.add_comm 1 n]
    omega

/-- Moving the first representative to the end preserves a full period's count. -/
private theorem rotated_period (f : Nat → Bool) (P : Nat) (period : ∀ n, f (n+P) = f n) :
    ((List.range P).filter (fun n => f (1+n))).length =
      ((List.range P).filter f).length := by
  simp only [filter_length]
  let g := fun n => if f n then 1 else 0
  have ends : f P = f 0 := by simpa using period 0
  have same : g P = g 0 := by simp only [g, ends]
  have balance := shifted_sum g P
  rw [same] at balance
  exact Nat.add_right_cancel balance

/-- For the inclusive interval from 1 to X, use the permitted residues starting
    at 1, including X as the last tested integer. -/
theorem admissible_closed_period_bound (marked : Nat → Bool) (m X : Nat) (odd : m%2=1)
    (allowed : ∀ x, marked x = true → allowedDivisors x)
    (units : ∀ x, marked x = true → m.Coprime x) :
    ((List.range' 1 X).filter marked).length ≤ (2*coprimeCount m)*(X/(8*m)+1) := by
  have closed : ((List.range' 1 X).filter marked).length =
      ((List.range X).filter (fun x => marked (1+x))).length := by
    simp only [List.range'_eq_map_range, ← List.countP_eq_length_filter,
      List.countP_map, Function.comp_def]
  rw [closed]
  apply periodic_survivor_bound (fun x => inClass false m (1+x))
    (fun x => marked (1+x)) (8*m) (2*coprimeCount m) X
  · omega
  · intro x
    simpa only [Nat.add_assoc] using permitted_periodic m (1+x)
  · rw [rotated_period (inClass false m) (8*m) (permitted_periodic m), Nat.mul_comm 8 m]
    exact class_list_length false m odd
  · intro x hx
    have hg := (units (1+x) hx).gcd_eq_one
    have good := allowed (1+x) hx (1+x) (Nat.dvd_refl _)
    simp [inClass, classHit, hg, good]

/-- Integer form of the finite paper bound on the closed interval [1,X]. -/
theorem admissible_closed_count_bound (marked : Nat → Bool)
    (allowed : ∀ n, marked n = true → allowedDivisors n) (j X : Nat) :
    (j+4)*((List.range' 1 X).filter marked).length ≤
      X+(j+4)*(2*coprimeCount (sieveMod j)) := by
  apply count_bound (M := sieveMod j)
  · exact reciprocal_growth (fun t => coprimeCount (sieveMod t)) sieveMod
      (fun t => coprimeCount_pos (sieveMod_pos t))
      (by rw [sieveMod_zero, coprimeCount_one]; exact Nat.le_refl 1) sieveMod_step j
  · exact admissible_closed_period_bound marked (sieveMod j) X (sieveMod_odd j)
      allowed (fun x hx => coprime_sieveMod (allowed x hx) j)

#print axioms admissible_closed_period_bound
#print axioms admissible_closed_count_bound

end BinaryCofactorDensity

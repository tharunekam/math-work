prelude
import Init.Data.List.Lemmas
import Init.Omega

/-! A necessary reciprocal-sum condition for a single weighted-cover certificate leaf. -/

namespace Fleet687.ReciprocalBarrier

private theorem sum_le_length_mul (buckets : List Nat) (cap : Nat)
    (bound : ∀ b ∈ buckets, b ≤ cap) : buckets.sum ≤ buckets.length * cap := by
  induction buckets with
  | nil => simp
  | cons b bs ih =>
    have first := bound b (by simp)
    have tail := ih (fun x hx => bound x (by simp [hx]))
    simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Nat.add_le_add first tail

private theorem sum_scaled_caps (free : List Nat) (period weight : Nat) (cap : Nat → Nat)
    (period_ok : ∀ p ∈ free, period / p * p = period)
    (mass : ∀ p ∈ free, weight ≤ p * cap p) :
    (free.map (fun p => period / p)).sum * weight ≤ period * (free.map cap).sum := by
  induction free with
  | nil => simp
  | cons p rest ih =>
    have mul_bound : period / p * weight ≤ period * cap p := calc
      _ ≤ period / p * (p * cap p) := Nat.mul_le_mul_left _ (mass p (by simp))
      _ = _ := by rw [← Nat.mul_assoc, period_ok p (by simp)]
    have tail := ih (fun q hq => period_ok q (by simp [hq]))
      (fun q hq => mass q (by simp [hq]))
    simpa [Nat.add_mul, Nat.mul_add] using Nat.add_le_add mul_bound tail

/-- If the reciprocals of the remaining moduli sum to at least one, no positive
weight on the sites can exceed the sum of their maximum residue-bucket capacities.
A common denominator keeps the entire statement in natural-number arithmetic. -/
theorem no_strict_leaf (free : List Nat) (period weight : Nat) (bins : Nat → List Nat)
    (cap : Nat → Nat) (positive : 0 < period)
    (period_ok : ∀ p ∈ free, period / p * p = period)
    (reciprocals : period ≤ (free.map (fun p => period / p)).sum)
    (counts : ∀ p ∈ free, (bins p).length = p)
    (masses : ∀ p ∈ free, (bins p).sum = weight)
    (capacities : ∀ p ∈ free, ∀ b ∈ bins p, b ≤ cap p) :
    weight ≤ (free.map cap).sum := by
  have local_bound : ∀ p ∈ free, weight ≤ p * cap p := by
    intro p hp
    simpa only [counts p hp, masses p hp] using
      sum_le_length_mul (bins p) (cap p) (capacities p hp)
  have products : period * weight ≤ period * (free.map cap).sum :=
    (Nat.mul_le_mul_right weight reciprocals).trans
      (sum_scaled_caps free period weight cap period_ok local_bound)
  apply Classical.byContradiction
  intro h
  have smaller : (free.map cap).sum < weight := by omega
  have contradiction := Nat.mul_lt_mul_of_pos_left smaller positive
  omega

end Fleet687.ReciprocalBarrier

#print axioms Fleet687.ReciprocalBarrier.no_strict_leaf

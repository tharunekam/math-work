import Erdos142Upper42
import Residual41
import CountTransfer
import SharpWitness90Finset

namespace Erdos142Interval90

/-- For every subset of the one-based interval of width at most 90, the
canonical four-term progression predicate gives an upper bound of 42. -/
theorem finset_le42 {n : ℕ} (hn : n ≤ 90) (T : Finset ℕ)
    (inside : T ⊆ Finset.Icc 1 n) (free : (T : Set ℕ).IsAPOfLengthFree 4) :
    T.card ≤ 42 := by
  refine FourAP90.intervalBound_of_count (n := 90) (b := 42)
    (fun _ h => DenseHalves.Global42.upper42 h) T ?_ free
  intro x hx
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (inside hx)
  exact Finset.mem_Icc.mpr ⟨lo, hi.trans hn⟩

/-- The same progression predicate has a 40-point witness and a universal
42-point upper bound on the identical interval. -/
theorem bounds90_le42 :
    (∃ T : Finset ℕ, T ⊆ Finset.Icc 1 90 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 40) ∧
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ 42) :=
  ⟨FourAP90.sharp_example, finset_le42 (n := 90) (by decide)⟩

/-- Up to reversal, only these five half-populations can exceed the target bound. -/
theorem remaining_pairs {s : Nat → Bool} (free : FourTermInterval.Free s 90)
    (h : 41 ≤ FourTermInterval.count s 0 90) :
    Remaining.RemainingPairs (FourTermInterval.count s 0 45) (FourTermInterval.count s 45 45) ∨
    Remaining.RemainingPairs (FourTermInterval.count s 45 45) (FourTermInterval.count s 0 45) :=
  Remaining.populations DenseHalves.Global42.exact_twenty_two free h

end Erdos142Interval90

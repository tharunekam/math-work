import Combined44
import CountTransfer
import SharpWitness90Finset

namespace Erdos142Interval90

/-- For every subset of the one-based interval of width at most 90, the
canonical four-term progression predicate gives an upper bound of 44. -/
theorem finset_le44 {n : ℕ} (hn : n ≤ 90) (T : Finset ℕ)
    (inside : T ⊆ Finset.Icc 1 n) (free : (T : Set ℕ).IsAPOfLengthFree 4) :
    T.card ≤ 44 := by
  refine FourAP90.intervalBound_of_count (n := 90) (b := 44)
    (fun _ h => CertifiedContiguous.upper44 h) T ?_ free
  intro x hx
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp (inside hx)
  exact Finset.mem_Icc.mpr ⟨lo, hi.trans hn⟩

/-- The same progression predicate has a 40-point witness and a universal
44-point upper bound on the identical interval. -/
theorem bounds90_le44 :
    (∃ T : Finset ℕ, T ⊆ Finset.Icc 1 90 ∧ (T : Set ℕ).IsAPOfLengthFree 4 ∧ T.card = 40) ∧
    (∀ T : Finset ℕ, T ⊆ Finset.Icc 1 90 → (T : Set ℕ).IsAPOfLengthFree 4 → T.card ≤ 44) :=
  ⟨FourAP90.sharp_example, finset_le44 (n := 90) (by decide)⟩

end Erdos142Interval90

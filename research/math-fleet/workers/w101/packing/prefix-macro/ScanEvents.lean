import ScanCells

open scoped BigOperators

namespace OblongPacking

/-- Any full-width packing replaces exactly the width that expires at an
interior horizontal boundary. Shapes and orientations are unrestricted. -/
theorem scan_ending_eq_starting {ι : Type*} (K : Finset ι) (lo hi w : ι → ℕ)
    (S : ℕ) (grow : ∀ i ∈ K, lo i < hi i)
    (filled : ∀ y < S, (∑ i ∈ K.filter (fun j => lo j ≤ y ∧ y < hi j), w i) = S)
    (t : ℕ) (ht : 0 < t) (htS : t < S) :
    (∑ i ∈ K.filter (fun j => hi j = t), w i) =
      ∑ i ∈ K.filter (fun j => lo j = t), w i := by
  have balance (i) (hK : i ∈ K) :
      (if lo i ≤ t ∧ t < hi i then w i else 0) + (if hi i = t then w i else 0) =
      (if lo i ≤ t-1 ∧ t-1 < hi i then w i else 0) + (if lo i = t then w i else 0) := by
    have h := grow i hK
    split_ifs <;> omega
  have total := Finset.sum_congr rfl balance
  simp only [Finset.sum_add_distrib] at total
  have after := filled t htS
  have before := filled (t-1) (by omega)
  simp only [Finset.sum_filter] at after before ⊢
  rw [after,before] at total
  exact Nat.add_left_cancel total

end OblongPacking

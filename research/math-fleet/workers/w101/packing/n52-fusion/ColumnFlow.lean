import OMAStatements.S_mo_314229

/-!
# Conservation of transverse lengths in an oblong tiling

The original cell-by-cell definition of a square tiling fixes the sum of the
heights across every column. At an interior grid line the height which starts
equals the height which ends. The coordinates and orientations are arbitrary.
-/

namespace OblongColumnFlow
open OMA.S_mo_314229

/-- The total height of the tiles meeting a column. -/
def loadAt (A : Finset ℕ) (x : ℕ → ℕ) (r : ℕ → Bool) (i : ℕ) : ℕ :=
  ∑ k ∈ A, if x k ≤ i ∧ i < x k + wd k (r k) then ht k (r k) else 0

/-- Count the disjoint intervals cut out of a column by the original tiling. -/
theorem column_load (A : Finset ℕ) (s : ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (cover : ∀ i < s, ∀ j < s, ∃! k, k ∈ A ∧ x k ≤ i ∧ i < x k + wd k (r k) ∧
      y k ≤ j ∧ j < y k + ht k (r k))
    (i : ℕ) (hi : i < s) : loadAt A x r i = s := by
  classical
  let active := A.filter (fun k => x k ≤ i ∧ i < x k + wd k (r k))
  let column (k : ℕ) := Finset.Ico (y k) (y k + ht k (r k))
  have union_eq : active.biUnion column = Finset.range s := by
    ext j
    constructor
    · intro hj
      obtain ⟨k, hk, h⟩ := Finset.mem_biUnion.mp hj
      have hA : k ∈ A := (Finset.mem_filter.mp hk).1
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp h).2 (bounds k hA).2)
    · intro hj
      obtain ⟨k, hk, _⟩ := cover i hi j (Finset.mem_range.mp hj)
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨hk.1, hk.2.1, hk.2.2.1⟩,
        Finset.mem_Ico.mpr ⟨hk.2.2.2.1, hk.2.2.2.2⟩⟩
  have disjoint : (active : Set ℕ).PairwiseDisjoint column := by
    intro k hk l hl different
    rw [Finset.disjoint_left]
    intro j hj hl'
    have hka := Finset.mem_filter.mp (show k ∈ active from hk)
    have hla := Finset.mem_filter.mp (show l ∈ active from hl)
    have hkj := Finset.mem_Ico.mp (show j ∈ Finset.Ico (y k) (y k + ht k (r k)) from hj)
    have hlj := Finset.mem_Ico.mp (show j ∈ Finset.Ico (y l) (y l + ht l (r l)) from hl')
    have hjlt := lt_of_lt_of_le hkj.2 (bounds k hka.1).2
    exact different ((cover i hi j hjlt).unique
      ⟨hka.1, hka.2.1, hka.2.2, hkj.1, hkj.2⟩
      ⟨hla.1, hla.2.1, hla.2.2, hlj.1, hlj.2⟩)
  have h := Finset.card_biUnion disjoint
  rw [union_eq, Finset.card_range] at h
  simpa [column, active, loadAt, Finset.sum_filter] using h.symm

/-- At an interior line, transverse length is conserved even when unrelated
tiles start and finish at that line. -/
theorem interior_balance (A : Finset ℕ) (s : ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (positive : ∀ k ∈ A, 0 < wd k (r k))
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (cover : ∀ i < s, ∀ j < s, ∃! k, k ∈ A ∧ x k ≤ i ∧ i < x k + wd k (r k) ∧
      y k ≤ j ∧ j < y k + ht k (r k))
    (i : ℕ) (hi : i + 1 < s) :
    (∑ k ∈ A, if x k = i+1 then ht k (r k) else 0) =
      ∑ k ∈ A, if x k + wd k (r k) = i+1 then ht k (r k) else 0 := by
  classical
  have previous := column_load A s x y r bounds cover i (by omega)
  have current := column_load A s x y r bounds cover (i+1) hi
  unfold loadAt at previous current
  have equality :
      (∑ k ∈ A, ((if x k ≤ i ∧ i < x k + wd k (r k) then ht k (r k) else 0) +
        (if x k = i+1 then ht k (r k) else 0))) =
      ∑ k ∈ A, ((if x k ≤ i+1 ∧ i+1 < x k + wd k (r k) then ht k (r k) else 0) +
        (if x k + wd k (r k) = i+1 then ht k (r k) else 0)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hw := positive k hk
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, previous, current] at equality
  exact Nat.add_left_cancel equality

#print axioms column_load
#print axioms interior_balance
end OblongColumnFlow

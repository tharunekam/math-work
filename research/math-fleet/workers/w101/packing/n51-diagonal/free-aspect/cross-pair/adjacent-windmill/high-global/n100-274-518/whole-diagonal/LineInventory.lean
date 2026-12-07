import OMAStatements.S_mo_314229

namespace W101.LineInventory

open OMA.S_mo_314229
open scoped BigOperators

private def inside (a w i : ℕ) : Prop := a ≤ i ∧ i < a+w

private theorem interval_card (a w s : ℕ) (fit : a+w ≤ s) :
    ((Finset.range s).filter fun i => a ≤ i ∧ i < a+w).card = w := by
  have same : ((Finset.range s).filter fun i => a ≤ i ∧ i < a+w) =
      Finset.Ico a (a+w) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [same, Nat.card_Ico]
  omega

private theorem count_ones (t : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ i ∈ t, if p i then (1 : ℕ) else 0) = (t.filter p).card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    by_cases e : p i <;> simp [hi, e, ih]

private theorem line_width (s : ℕ) (row : Finset ℕ) (x w : ℕ → ℕ)
    (fit : ∀ k ∈ row, x k + w k ≤ s)
    (cover : ∀ i < s, ∃! k, k ∈ row ∧ inside (x k) (w k) i) :
    ∑ k ∈ row, w k = s := by
  classical
  calc
    _ = ∑ k ∈ row, ∑ i ∈ Finset.range s, if inside (x k) (w k) i then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [count_ones]
      exact (interval_card (x k) (w k) s (fit k hk)).symm
    _ = ∑ i ∈ Finset.range s, ∑ k ∈ row, if inside (x k) (w k) i then (1:ℕ) else 0 :=
      Finset.sum_comm
    _ = ∑ _i ∈ Finset.range s, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨k, hk, unique⟩ := cover i (Finset.mem_range.mp hi)
      rw [Finset.sum_eq_single k]
      · simp [hk.2]
      · intro z hz ne
        have h : ¬ inside (x z) (w z) i := fun h => ne (unique z ⟨hz,h⟩)
        simp [h]
      · exact fun h => (h hk.1).elim
    _ = s := by simp

/-- Every tiling of the registered square supplies two families of complete
lines, with a shared orientation for each oblong. The vertical extent counts
its horizontal lines, and the horizontal extent counts its vertical lines. -/
theorem tiles_line_inventory (A : Finset ℕ) (tiled : Tiles A) :
    ∃ s : ℕ, 0 < s ∧ ∃ r : ℕ → Bool, ∃ H V : ℕ → Finset ℕ,
      (∀ j < s, H j ⊆ A ∧ ∑ k ∈ H j, wd k (r k) = s) ∧
      (∀ i < s, V i ⊆ A ∧ ∑ k ∈ V i, ht k (r k) = s) ∧
      (∀ k ∈ A, ((Finset.range s).filter fun j => k ∈ H j).card = ht k (r k) ∧
                ((Finset.range s).filter fun i => k ∈ V i).card = wd k (r k)) := by
  classical
  obtain ⟨s, hs, x, y, r, fits, cover⟩ := tiled
  let H := fun j => A.filter fun k => inside (y k) (ht k (r k)) j
  let V := fun i => A.filter fun k => inside (x k) (wd k (r k)) i
  refine ⟨s, hs, r, H, V, ?_, ?_, ?_⟩
  · intro j hj
    refine ⟨Finset.filter_subset _ _, line_width s (H j) x (fun k => wd k (r k)) ?_ ?_⟩
    · intro k hk
      exact (fits k (Finset.mem_filter.mp hk).1).1
    · intro i hi
      obtain ⟨k, hk, unique⟩ := cover i hi j hj
      refine ⟨k, ⟨Finset.mem_filter.mpr ⟨hk.1, hk.2.2.2⟩, hk.2.1, hk.2.2.1⟩, ?_⟩
      intro z hz
      obtain ⟨hzA, hzj⟩ := Finset.mem_filter.mp hz.1
      exact unique z ⟨hzA, hz.2.1, hz.2.2, hzj.1, hzj.2⟩
  · intro i hi
    refine ⟨Finset.filter_subset _ _, line_width s (V i) y (fun k => ht k (r k)) ?_ ?_⟩
    · intro k hk
      exact (fits k (Finset.mem_filter.mp hk).1).2
    · intro j hj
      obtain ⟨k, hk, unique⟩ := cover i hi j hj
      refine ⟨k, ⟨Finset.mem_filter.mpr ⟨hk.1, hk.2.1, hk.2.2.1⟩, hk.2.2.2⟩, ?_⟩
      intro z hz
      obtain ⟨hzA, hzi⟩ := Finset.mem_filter.mp hz.1
      exact unique z ⟨hzA, hzi.1, hzi.2, hz.2.1, hz.2.2⟩
  · intro k hk
    constructor
    · simpa [H, inside, hk] using interval_card (y k) (ht k (r k)) s (fits k hk).2
    · simpa [V, inside, hk] using interval_card (x k) (wd k (r k)) s (fits k hk).1

#print axioms tiles_line_inventory

end W101.LineInventory

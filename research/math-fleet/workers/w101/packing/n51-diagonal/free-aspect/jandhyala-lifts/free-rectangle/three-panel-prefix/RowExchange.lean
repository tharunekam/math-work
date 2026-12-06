import LineInventory

/-! Equal row widths give a necessary subset-sum condition during bottom-row
enumeration. A bottom tile outside the chosen set is assumed to remain in the
later row. The newly entering tiles must supply the full vacated width. -/

namespace W101.RowExchange

open OMA.S_mo_314229
open scoped BigOperators

theorem vacated_width {A bottom later chosen : Finset ℕ} (width : ℕ → ℕ)
    (subset : later ⊆ A) (selected : chosen ⊆ bottom)
    (still_present : ∀ k ∈ bottom, k ∉ chosen → k ∈ later)
    (equal_width : ∑ k ∈ bottom, width k = ∑ k ∈ later, width k) :
    ∃ incoming ⊆ A \ chosen,
      ∑ k ∈ chosen \ later, width k = ∑ k ∈ incoming, width k := by
  classical
  have removed : chosen \ later = bottom \ later := by
    ext k
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨hk, gone⟩
      exact ⟨selected hk, gone⟩
    · rintro ⟨hk, gone⟩
      refine ⟨?_, gone⟩
      by_contra absent
      exact gone (still_present k hk absent)
  refine ⟨later \ bottom, ?_, ?_⟩
  · intro k hk
    obtain ⟨enter, fresh⟩ := Finset.mem_sdiff.mp hk
    exact Finset.mem_sdiff.mpr ⟨subset enter, fun h => fresh (selected h)⟩
  · rw [removed]
    exact Finset.sum_sdiff_eq_sum_sdiff_iff.mpr equal_width

/-- The row exchange condition holds at every height of a tiled square with
the same orientation choice for each oblong. -/
theorem tiles_bottom_exchange (A : Finset ℕ) (tiled : Tiles A) :
    ∃ s : ℕ, 0 < s ∧ ∃ r : ℕ → Bool, ∃ H : ℕ → Finset ℕ,
      (∀ j < s, H j ⊆ A ∧ ∑ k ∈ H j, wd k (r k) = s) ∧
      ∀ j < s, ∀ chosen ⊆ H 0,
        (∀ k ∈ H 0, k ∉ chosen → k ∈ H j) →
        ∃ incoming ⊆ A \ chosen,
          ∑ k ∈ chosen \ H j, wd k (r k) = ∑ k ∈ incoming, wd k (r k) := by
  obtain ⟨s, hs, r, H, _, hrows, _, _⟩ :=
    W101.LineInventory.tiles_line_inventory A tiled
  refine ⟨s, hs, r, H, hrows, ?_⟩
  intro j hj chosen selected still_present
  exact vacated_width (fun k => wd k (r k)) (hrows j hj).1 selected
    still_present ((hrows 0 hs).2.trans (hrows j hj).2.symm)

#print axioms vacated_width
#print axioms tiles_bottom_exchange

end W101.RowExchange

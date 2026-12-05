import W96FiniteDeletion
import W96SumDeletion

/-! Deleting old tail marks to accommodate differences and sums of a new finite mark. -/

namespace W96ProtectedGap

/-- Differences introduced between a new mark and the old finite marks below it. -/
def newGaps (F : Finset ℕ) (m : ℕ) : Finset ℕ :=
  F.image (fun f => m-f)

/-- When the gap from `t` to `m` was missing, differences from the old finite
marks to `m` can be removed from the tail while keeping `t`. -/
theorem protected_gap_deletion {T : Set ℕ} (hT : IsSidon T) (F : Finset ℕ)
    {t g m : ℕ} (hm : m = t+g) (far : ∀ f ∈ F, 2*f ≤ m)
    (missing : ∀ f ∈ F, ∀ x ∈ T, x+g ≠ f) :
    ∃ R : Finset ℕ, R.card ≤ F.card ∧ t ∉ R ∧
      (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧
      ∀ x ∈ T, ∀ y ∈ T ∖ (R : Set ℕ), x < y → y-x ∉ newGaps F m := by
  obtain ⟨E, sub, size, hits⟩ := W96FiniteDeletion.upper_endpoints hT (newGaps F m)
  let R := E.filter (fun y => m ≤ 2*y ∧ y ≠ t)
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · calc
      R.card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (newGaps F m).card := size
      _ ≤ F.card := Finset.card_image_le
  · intro ht
    exact (Finset.mem_filter.mp ht).2.2 rfl
  · intro y hy
    obtain ⟨he, hbound, _⟩ := Finset.mem_filter.mp hy
    exact ⟨sub he, hbound⟩
  · intro x hx y hy hxy bad
    obtain ⟨f, hf, he⟩ := Finset.mem_image.mp bad
    have hfbound := far f hf
    have hlarge : m ≤ 2*y := by omega
    have hne : y ≠ t := by
      intro eq
      exact missing f hf x hx (by omega)
    exact hy.2 (Finset.mem_filter.mpr ⟨hits x hx y hy.1 hxy bad, hlarge, hne⟩)

/-- One finite deletion handles both kinds of labels for the one-mark
extension. The old tail endpoint `t` remains and no mark below `m/2` is lost. -/
theorem protected_sum_gap_deletion {T : Set ℕ} (hT : IsSidon T) (F : Finset ℕ)
    {t g m : ℕ} (hg : 0 < g) (hm : m = t+g) (far : ∀ f ∈ F, 2*f ≤ m)
    (missingUp : ∀ f ∈ F, f+g ∉ T) (missingDown : ∀ f ∈ F, ∀ x ∈ T, x+g ≠ f) :
    ∃ R : Finset ℕ, R.card ≤ 2*F.card+1 ∧ t ∉ R ∧
      (∀ y ∈ R, y ∈ T ∧ m ≤ 2*y) ∧
      (∀ x ∈ T, ∀ y ∈ T ∖ (R : Set ℕ), x < y → y-x ∉ newGaps F m) ∧
      ∀ x ∈ T ∖ (R : Set ℕ), ∀ y ∈ T ∖ (R : Set ℕ),
        x+y ∉ W96SumDeletion.newSums F m := by
  obtain ⟨D, dsize, dt, dloc, gaps⟩ := protected_gap_deletion hT F hm far missingDown
  obtain ⟨P, psize, pt, ploc, sums⟩ :=
    W96SumDeletion.protected_sum_deletion hT F hg hm missingUp
  have keepD {z : ℕ} (hz : z ∈ T ∖ ((D ∪ P : Finset ℕ) : Set ℕ)) :
      z ∈ T ∖ (D : Set ℕ) :=
    ⟨hz.1, fun hd => hz.2 (Finset.mem_union_left _ hd)⟩
  have keepP {z : ℕ} (hz : z ∈ T ∖ ((D ∪ P : Finset ℕ) : Set ℕ)) :
      z ∈ T ∖ (P : Set ℕ) :=
    ⟨hz.1, fun hp => hz.2 (Finset.mem_union_right _ hp)⟩
  refine ⟨D ∪ P, ?_, ?_, ?_, fun x hx y hy => gaps x hx y (keepD hy),
    fun x hx y hy => sums x (keepP hx) y (keepP hy)⟩
  · have hu := Finset.card_union_le D P
    omega
  · intro ht
    exact (Finset.mem_union.mp ht).elim dt pt
  · intro y hy
    exact (Finset.mem_union.mp hy).elim (dloc y) (ploc y)

end W96ProtectedGap

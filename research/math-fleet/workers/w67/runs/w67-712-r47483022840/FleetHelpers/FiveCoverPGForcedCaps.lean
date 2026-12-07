import Mathlib

/-! Soundness of the forced-cap pruning step in the partitioned PG cap search.
The finite geometry and computation are separate from these transfer lemmas. -/
namespace FleetHelpers.FiveCoverPGForcedCaps

/-- Future pair-overlap costs cannot decrease as already covered rows grow. -/
theorem overlap_mono {α : Type*} [DecidableEq α]
    (covered covered' hit : Finset α) (h : covered ⊆ covered') :
    (hit ∩ covered).card ≤ (hit ∩ covered').card := by
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hhit, hcov⟩ := Finset.mem_inter.mp hq
  exact Finset.mem_inter.mpr ⟨hhit, h hcov⟩

/-- A row outside both the prefix and every admissible future pair must
be covered by an extra. The remaining pair set is a subset of candidates. -/
theorem forced_cover {α β γ : Type*} [DecidableEq α]
    (rows covered forced : Finset α)
    (candidates pairs : Finset β) (extras : Finset γ)
    (pairHit : β → Finset α) (extraHit : γ → Finset α)
    (hpairs : pairs ⊆ candidates)
    (hforced : ∀ q ∈ forced, q ∈ rows ∧ q ∉ covered ∧
      ∀ p ∈ candidates, q ∉ pairHit p)
    (hcover : ∀ q ∈ rows, q ∈ covered ∨
      (∃ p ∈ pairs, q ∈ pairHit p) ∨ (∃ e ∈ extras, q ∈ extraHit e)) :
    ∀ q ∈ forced, ∃ e ∈ extras, q ∈ extraHit e := by
  intro q hq
  obtain ⟨hrow, hn, hp⟩ := hforced q hq
  rcases hcover q hrow with h | h | h
  · exact (hn h).elim
  · obtain ⟨p, hmem, hhit⟩ := h
    exact (hp p (hpairs hmem) hhit).elim
  · exact h

/-- Counting forced-row incidences gives the necessary extra-gain bound.
Any upper bound on the sum of the selected gains, for example the sum of
the budget-largest admissible gains, must be at least the forced row count. -/
theorem forced_gain_bound {α γ : Type*} [DecidableEq α]
    (forced : Finset α) (extras : Finset γ)
    (extraHit : γ → Finset α) (gain : γ → ℕ)
    (hcover : ∀ q ∈ forced, ∃ e ∈ extras, q ∈ extraHit e)
    (hgain : ∀ e ∈ extras,
      (∑ q ∈ forced, if q ∈ extraHit e then (1 : ℕ) else 0) ≤ gain e) :
    forced.card ≤ ∑ e ∈ extras, gain e := by
  classical
  calc
    forced.card = ∑ _q ∈ forced, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ forced, ∑ e ∈ extras, if q ∈ extraHit e then (1 : ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨e, he, hhit⟩ := hcover q hq
      have hs : (if q ∈ extraHit e then (1 : ℕ) else 0) ≤
          ∑ e' ∈ extras, if q ∈ extraHit e' then (1 : ℕ) else 0 :=
        Finset.single_le_sum
          (f := fun e' => if q ∈ extraHit e' then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) he
      simpa [hhit] using hs
    _ = ∑ e ∈ extras, ∑ q ∈ forced, if q ∈ extraHit e then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ e ∈ extras, gain e := Finset.sum_le_sum hgain

end FleetHelpers.FiveCoverPGForcedCaps

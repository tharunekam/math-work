import Mathlib

/-! The hereditary old-row filter is a consequence of the covering premise,
not an assumption on the full hypergraph. The finite orbit roster and its
native exclusions still require independent registration. -/
namespace FleetHelpers.FiveCoverPGHereditary

variable {α : Type*} [DecidableEq α]

/-- All old projective triples lying in q have been deleted. -/
def residual (pg D : Finset (Finset α)) (q : Finset α) : Prop :=
  ∀ t ∈ pg, t ⊆ q → t ∈ D

theorem residual_mono {pg D E : Finset (Finset α)} {q : Finset α}
    (hDE : D ⊆ E) (hq : residual pg D q) : residual pg E q := by
  intro t ht hsub
  exact hDE (hq t ht hsub)

/-- In an old row without a retained projective triple, any cover by
the retained projective triples and the extras must hit using an extra. -/
theorem cover_residual (pg D extras rows : Finset (Finset α))
    (hcover : ∀ q ∈ rows, ∃ t ∈ (pg \ D) ∪ extras, t ⊆ q) :
    ∀ q ∈ rows, residual pg D q → ∃ t ∈ extras, t ⊆ q := by
  intro q hq hres
  obtain ⟨t, ht, hsub⟩ := hcover q hq
  rcases Finset.mem_union.mp ht with hp | he
  · obtain ⟨hpg, hnD⟩ := Finset.mem_sdiff.mp hp
    exact (hnD (hres t hpg hsub)).elim
  · exact ⟨t, he, hsub⟩

/-- A relaxed cover with budget b transfers unchanged to every smaller
deleted set, because the smaller residual row set is contained in the larger. -/
theorem hereditary_cover (pg D E rows : Finset (Finset α)) (b : ℕ)
    (hDE : D ⊆ E)
    (hbig : ∃ extras : Finset (Finset α), extras.card ≤ b ∧
      ∀ q ∈ rows, residual pg E q → ∃ t ∈ extras, t ⊆ q) :
    ∃ extras : Finset (Finset α), extras.card ≤ b ∧
      ∀ q ∈ rows, residual pg D q → ∃ t ∈ extras, t ⊆ q := by
  obtain ⟨extras, hb, hc⟩ := hbig
  exact ⟨extras, hb, fun q hq hr => hc q hq (residual_mono hDE hr)⟩

end FleetHelpers.FiveCoverPGHereditary

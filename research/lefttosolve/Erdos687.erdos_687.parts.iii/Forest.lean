import Mathlib

namespace Fleet687

/-- Index a forest so that every parent precedes its children. An element of the
union is counted in a row with no earlier occurrence, so one may deduct each
row's intersection with its parent, simultaneously. -/
theorem forest_capacity {k : ℕ} (rows : Fin k → Finset ℕ)
    (parent : Fin k → Option (Fin k))
    (earlier : ∀ i j, parent i = some j → j < i) :
    (Finset.univ.biUnion rows).card ≤
      ∑ i, ((rows i) \ ((parent i).elim ∅ rows)).card := by
  classical
  let fresh (i : Fin k) := (rows i) \ ((parent i).elim ∅ rows)
  have sub : Finset.univ.biUnion rows ⊆ Finset.univ.biUnion fresh := by
    intro x hx
    obtain ⟨i, _, hix⟩ := Finset.mem_biUnion.mp hx
    let hits := Finset.univ.filter (fun j : Fin k => x ∈ rows j)
    have nonempty : hits.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hix⟩⟩
    let m := hits.min' nonempty
    have hm : m ∈ hits := Finset.min'_mem hits nonempty
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hm).2, ?_⟩⟩
    cases hpar : parent m with
    | none => simp
    | some j =>
      intro hj
      have hjhit : j ∈ hits := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩
      exact (not_lt_of_ge (Finset.min'_le hits j hjhit)) (earlier m j hpar)
  exact (Finset.card_le_card sub).trans Finset.card_biUnion_le

end Fleet687

import StoppingIncidence

/-! Soundness of the two local propagation rules in the seven-vertex
certificate. These statements concern the original physical missing ridges
in arbitrary ranks and are independent of the search implementation. -/
namespace W112.StoppingCertificates
open OMA.S_mo_364725 W112.SecondWeight W112.StoppingFamilies

/-- If an even dependency uses only previously selected ridges together
with a pivot ridge, then the pivot cannot also be missing. This justifies
each explicit parity witness in the finite replay. -/
theorem exclude_even_pivot {m p : ℕ} {Y chosen W : Family m} {pivot : Face m}
    (hp : 2≤p) (ac : Acyclic Y) (lower : ∀f : Face m,f.card=p-1 → f∈Y)
    (old : chosen⊆missing Y p) (support : W⊆insert pivot chosen) (ne : W.Nonempty)
    (even : ∀T : Face m,T.card=p+1 → Even (W112.StoppingIncidence.occupancy W T)) :
    pivot∉missing Y p := by
  intro miss
  have sub : W⊆missing Y p := support.trans (Finset.insert_subset miss old)
  obtain ⟨T,dt,odd⟩ := W112.StoppingIncidence.odd_in_subfamily hp ac lower sub ne
  obtain ⟨a,ea⟩ := even T dt
  obtain ⟨b,eb⟩ := odd
  omega

/-- A physical coface with exactly one currently selected ridge must admit
a further still-compatible member. Taking an empty list produces a closed
leaf and taking a singleton forces the remaining ridge. -/
theorem branch_at_coface {m p : ℕ} {C candidates : Family m} (stop : Stopping C)
    {e T : Face m} (he : e∈C) (dt : T.card=p+1) (de : e.card=p) (et : e⊆T)
    (permitted : ∀ s∈C,s⊆T → s≠e → s∈candidates) :
    ∃s∈candidates,s∈C ∧ s≠e ∧ s⊆T := by
  classical
  have pos : 0<(T \ e).card := by rw [Finset.card_sdiff_of_subset et,dt,de];omega
  obtain ⟨v,ht⟩ := Finset.card_pos.mp pos
  obtain ⟨vt,ve⟩ := Finset.mem_sdiff.mp ht
  obtain ⟨s,hs,vs,near⟩ := stop e he v ve
  have ne : s≠e := fun eq => ve (eq ▸ vs)
  have inside := near.trans (Finset.insert_subset vt et)
  exact ⟨s,permitted s hs inside ne,hs,ne,inside⟩

end W112.StoppingCertificates

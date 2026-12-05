import W251Complement

/-! # Induced triple systems on an injectively sampled vertex set -/

namespace W251Pullback

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- Triples on the sampled vertices whose images are edges of the host. -/
def pullback (f : V ↪ W) (H : Finset (Finset W)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 3).filter (fun e => e.map f ∈ H)

omit [Fintype W] [DecidableEq V] in
theorem mem_pullback (f : V ↪ W) (H : Finset (Finset W)) (e : Finset V) :
    e ∈ pullback f H ↔ e.card = 3 ∧ e.map f ∈ H := by
  simp only [pullback, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

theorem map_induce (f : V ↪ W) (H : Finset (Finset W))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    ((pullback f H).hypergraphInduce S).map (Finset.mapEmbedding f).toEmbedding =
      H.hypergraphInduce (S.map f) := by
  ext e
  constructor
  · intro he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨htH, htS⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨((mem_pullback f H t).mp htH).2, Finset.map_subset_map.mpr htS⟩
  · intro he
    obtain ⟨heH, heS⟩ := Finset.mem_filter.mp he
    have ht : e ∈ (S.map f).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨heS, (Finset.mem_powersetCard.mp (hH heH)).2⟩
    rw [Finset.powersetCard_map] at ht
    obtain ⟨t, hface, hmap⟩ := Finset.mem_map.mp ht
    obtain ⟨htS, ht3⟩ := Finset.mem_powersetCard.mp hface
    have heH' : t.map f ∈ H := by
      change t.map f = e at hmap
      rwa [hmap]
    apply Finset.mem_map.mpr
    exact ⟨t, Finset.mem_filter.mpr ⟨(mem_pullback f H t).mpr ⟨ht3, heH'⟩, htS⟩, hmap⟩

theorem induce_card_eq (f : V ↪ W) (H : Finset (Finset W))
    (hH : H ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    ((pullback f H).hypergraphInduce S).card = (H.hypergraphInduce (S.map f)).card := by
  rw [← map_induce f H hH S, Finset.card_map]

theorem avoids_pullback (f : V ↪ W) (H : Finset (Finset W))
    (hH : H ⊆ Finset.univ.powersetCard 3) (ha : W251Complement.AvoidsZeroThree H) :
    W251Complement.AvoidsZeroThree (pullback f H) := by
  intro S hS
  rw [induce_card_eq f H hH S]
  exact ha (S.map f) (by simpa only [Finset.card_map] using hS)

end W251Pullback

import W390CloneBridge

namespace W390Clone

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Induced four-sets forbidden by the simultaneous removal problem. -/
def violations (G : Finset (Finset V)) : Finset (Finset V) :=
  (Finset.univ.powersetCard 4).filter (fun S =>
    (G.hypergraphInduce S).card = 1 ∨ (G.hypergraphInduce S).card = 4)

theorem mem_violations (G : Finset (Finset V)) (S : Finset V) :
    S ∈ violations G ↔ S.card = 4 ∧
      ((G.hypergraphInduce S).card = 1 ∨ (G.hypergraphInduce S).card = 4) := by
  simp only [violations, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- Mark one vertex per violating set. Cloning unmarked vertices repairs both
forbidden patterns, with a bound linear in the number of violations. -/
theorem sparse_repair (G : Finset (Finset V)) (hG : G ⊆ Finset.univ.powersetCard 3)
    (hsparse : (violations G).card < Fintype.card V) :
    ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧ W390Structure.Clean H ∧
      (G \ H).card + (H \ G).card ≤ (violations G).card * (Fintype.card V).choose 2 := by
  classical
  let B := violations G
  have nonempty : ∀ S : ↥B, (S : Finset V).Nonempty := by
    intro S
    have hcard := ((mem_violations G S.val).mp S.property).1
    exact Finset.card_pos.mp (by omega)
  choose mark hmark using nonempty
  let X := B.attach.image mark
  let C := Finset.univ \ X
  have hX : X.card ≤ B.card := by
    calc
      X.card ≤ B.attach.card := Finset.card_image_le
      _ = B.card := Finset.card_attach
  have cardC : C.card + X.card = Fintype.card V := by
    simpa only [C, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ X)
  have lt : B.card < Fintype.card V := hsparse
  have hC : C.Nonempty := Finset.card_pos.mp (by omega)
  have safe : CleanOn G C := by
    intro S sub hs
    have outside : S ∉ B := by
      intro hS
      let s : ↥B := ⟨S, hS⟩
      have inX : mark s ∈ X := Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩
      exact (Finset.mem_sdiff.mp (sub (hmark s))).2 inX
    constructor
    · intro hone
      exact outside ((mem_violations G S).mpr ⟨hs, Or.inl hone⟩)
    · intro hfour
      exact outside ((mem_violations G S).mpr ⟨hs, Or.inr hfour⟩)
  obtain ⟨H, uniform, clean, edits⟩ := repair_from_clean_vertices G hG C hC safe
  have comp : Finset.univ \ C = X := by
    ext x
    simp [C]
  rw [comp] at edits
  exact ⟨H, uniform, clean, edits.trans (Nat.mul_le_mul_right _ hX)⟩

end W390Clone

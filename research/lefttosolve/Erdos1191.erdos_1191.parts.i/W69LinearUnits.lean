import W69Linear

/-! # Quadratic counting for arbitrary finite linear grammars -/

namespace W69Linear

private def unitStep {V T R b} (G : Grammar V T R b) (v w : V) : Prop :=
  ∃ r, v = G.lhs r ∧ w = G.child r ∧ G.pre r = [] ∧ G.post r = []

private abbrev Terminal {V T R b} (G : Grammar V T R b) :=
  {p : V × T // Relation.ReflTransGen (unitStep G) p.1 (G.terminalLhs p.2)}

private abbrev Wrapping {V T R b} (G : Grammar V T R b) :=
  {p : V × R // Relation.ReflTransGen (unitStep G) p.1 (G.lhs p.2) ∧
    0 < (G.pre p.2).length + (G.post p.2).length}

private def normalized {V T R b} (G : Grammar V T R b) :
    Grammar V (Terminal G) (Wrapping G) b where
  start := G.start
  terminalLhs := fun p => p.val.1
  terminalWord := fun p => G.terminalWord p.val.2
  lhs := fun p => p.val.1
  child := fun p => G.child p.val.2
  pre := fun p => G.pre p.val.2
  post := fun p => G.post p.val.2

private theorem prepend_units {V T R b} {G : Grammar V T R b} {v w u}
    (reach : Relation.ReflTransGen (unitStep G) v w) :
    Generates G w u → Generates G v u := by
  induction reach with
  | refl => exact id
  | tail _ last ih =>
    intro hu
    obtain ⟨r, rfl, rfl, hp, hs⟩ := last
    apply ih
    simpa only [hp, hs, List.nil_append, List.append_nil] using Generates.wrap r hu

private theorem derives_normalized {V T R b} {G : Grammar V T R b} {v w}
    (h : Generates G v w) : ∀ z, Relation.ReflTransGen (unitStep G) z v →
      Generates (normalized G) z w := by
  induction h with
  | terminal t =>
    intro z hz
    exact Generates.terminal (G := normalized G) (⟨(z,t),hz⟩ : Terminal G)
  | wrap r hu ih =>
    intro z hz
    by_cases hp : 0 < (G.pre r).length + (G.post r).length
    · exact Generates.wrap (G := normalized G) (⟨(z,r),hz,hp⟩ : Wrapping G)
        (ih _ .refl)
    · have hl : G.pre r = [] := List.length_eq_zero_iff.mp (by omega)
      have hr : G.post r = [] := List.length_eq_zero_iff.mp (by omega)
      have newReach : Relation.ReflTransGen (unitStep G) z (G.child r) :=
        hz.tail ⟨r,rfl,rfl,hl,hr⟩
      simpa only [hl, hr, List.nil_append, List.append_nil] using ih z newReach

private theorem normalized_iff {V T R b} (G : Grammar V T R b) (v w) :
    Generates (normalized G) v w ↔ Generates G v w := by
  constructor
  · intro h
    induction h with
    | terminal t => exact prepend_units t.property (Generates.terminal t.val.2)
    | wrap r hu ih => exact prepend_units r.property.1 (Generates.wrap r.val.2 ih)
  · intro h
    exact derives_normalized h _ .refl

/-- An arbitrary finite linear grammar has quadratically many Sidon values at
any one length. Its wrapping rules may include units or cycles of units. -/
theorem cardinal_bound {V T R : Type*} [Fintype V] [Fintype T] [Fintype R] {b : ℕ}
    (G : Grammar V T R b) (n : ℕ) (hs : IsSidon (values G n)) :
    (values G n).Finite ∧ (values G n).ncard ≤ 1 +
      (Fintype.card V * Fintype.card T) * (n+1) +
      (Fintype.card V * Fintype.card R) * (n+1)^2 := by
  classical
  have same : values (normalized G) n = values G n := by
    ext z
    change (∃ w, Generates (normalized G) G.start w ∧ w.length = n ∧ W69CNF.value w = z) ↔ _
    simp only [normalized_iff, values, Set.mem_ofPred_eq]
  have proper : ∀ r : Wrapping G, 0 < ((normalized G).pre r).length +
      ((normalized G).post r).length := fun r => r.property.2
  obtain ⟨hf, hc⟩ := cardinal_bound_of_proper (normalized G) proper n (same.symm ▸ hs)
  rw [same] at hf hc
  have ht : Fintype.card (Terminal G) ≤ Fintype.card V * Fintype.card T := by
    simpa only [Fintype.card_prod] using
      Fintype.card_le_of_injective (fun x : Terminal G => x.val) Subtype.val_injective
  have hr : Fintype.card (Wrapping G) ≤ Fintype.card V * Fintype.card R := by
    simpa only [Fintype.card_prod] using
      Fintype.card_le_of_injective (fun x : Wrapping G => x.val) Subtype.val_injective
  exact ⟨hf, hc.trans (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right (n+1) ht) 1) (Nat.mul_le_mul_right ((n+1)^2) hr))⟩

end W69Linear

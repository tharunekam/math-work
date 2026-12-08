import FleetHelpers.Blowup

/-! Simultaneous multiplicity links, with monochromatic internal edges.
This module uses the same finite-hypergraph signature as Blowup. It is a
candidate awaiting the official Mathlib/Lean replay, not a kernel receipt. -/

namespace FleetHelpers.MultiplicityLink

open Finset FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- A repeated colour is inspected with its entire fibre in the edge.
Mixed edges must have at least two companion vertices, projecting to
a lower-rank link. Monochromatic edges instead use an internal family. -/
noncomputable def family (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V))
    (r : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard r).filter fun e =>
    (Set.InjOn f (e : Set V) → e.image f ∈ H) ∧
    ∀ i (A T : Finset V), A ∪ T = e →
      (∀ x ∈ A, f x = i) → (∀ x ∈ T, f x ≠ i) → 2 ≤ A.card →
      (T = ∅ ∧ e ∈ I i) ∨
        (2 ≤ T.card ∧ T ∈ liftFamily f (L i A.card) (r-A.card))

theorem uniform (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V))
    (r : ℕ) : (family f H L I r).IsUniform r := by
  classical
  exact fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
private theorem fibre_disjoint (f : V → W) (i : W) {A T : Finset V}
    (ha : ∀ x ∈ A, f x = i) (ht : ∀ x ∈ T, f x ≠ i) :
    Disjoint A T :=
  disjoint_left.mpr fun x hx hy => ht x hy (ha x hx)

/-- A collision in the full clique, not merely in a selected edge, fixes the
multiplicity of the lower-rank obstruction. For the large-fibre case, an
edge with exactly r−1 occurrences has only one companion and is illegal. -/
theorem clique_free (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V))
    {r k : ℕ} (hr : 4 ≤ r) (hk : r ≤ k)
    (base : ¬ H.ContainsCompleteHypergraph r k)
    (links : ∀ i s, 2 ≤ s → s ≤ r-2 →
      ¬ (L i s).ContainsCompleteHypergraph (r-s) (k-s))
    (inside : ∀ i, ¬ (I i).ContainsCompleteHypergraph r k) :
    ¬ (family f H L I r).ContainsCompleteHypergraph r k := by
  classical
  rintro ⟨S, sz, allEdges⟩
  by_cases inj : Set.InjOn f (S : Set V)
  · apply base
    apply clique_projects f H (by omega) hk
    refine ⟨S, sz, ?_⟩
    intro e he
    obtain ⟨sub, ec⟩ := mem_powersetCard.mp he
    have restricted : Set.InjOn f (e : Set V) :=
      fun _ hx _ hy h => inj (sub hx) (sub hy) h
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ec⟩,
      restricted, (mem_filter.mp (allEdges he)).2.1 restricted⟩
  · have collision : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = f y := by
      by_contra hn
      apply inj
      intro x hx y hy hxy
      by_contra hne
      exact hn ⟨x, hx, y, hy, hne, hxy⟩
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := collision
    let i := f x
    let A := S.filter (fun v => f v = i)
    let U := S.filter (fun v => f v ≠ i)
    have aS : A ⊆ S := filter_subset _ _
    have uS : U ⊆ S := filter_subset _ _
    have aColour : ∀ v ∈ A, f v = i := fun _ hv => (mem_filter.mp hv).2
    have uColour : ∀ v ∈ U, f v ≠ i := fun _ hv => (mem_filter.mp hv).2
    have au : A ∪ U = S := by
      ext v
      constructor
      · intro hv
        rcases mem_union.mp hv with hv | hv
        · exact aS hv
        · exact uS hv
      · intro hv
        by_cases hi : f v = i
        · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hv, hi⟩))
        · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hv, hi⟩))
    have total : A.card + U.card = k := by
      rw [← card_union_of_disjoint (fibre_disjoint f i aColour uColour), au, sz]
    have twoA : 2 ≤ A.card := by
      have xa : x ∈ A := mem_filter.mpr ⟨hx, rfl⟩
      have ya : y ∈ A := mem_filter.mpr ⟨hy, heq.symm⟩
      have : 1 < A.card := one_lt_card.mpr ⟨x, xa, y, ya, hxy⟩
      omega
    by_cases emptyU : U = ∅
    · apply inside i
      refine ⟨S, sz, ?_⟩
      intro e he
      obtain ⟨sub, ec⟩ := mem_powersetCard.mp he
      have SA : S = A := by simpa [emptyU] using au.symm
      have mono : ∀ v ∈ e, f v = i := by
        intro v hv
        have va : v ∈ A := SA ▸ sub hv
        exact aColour v va
      have legal := (mem_filter.mp (allEdges he)).2.2 i e ∅
        (union_empty e) mono (by simp) (by omega)
      rcases legal with h | h
      · exact h.2
      · simp at h
    · have unonempty : U.Nonempty := nonempty_iff_ne_empty.mpr emptyU
      by_cases large : r-1 ≤ A.card
      · obtain ⟨P, _, hPA, hPc⟩ :=
          exists_subsuperset_card_eq (empty_subset A)
            (show (∅ : Finset V).card ≤ r-1 by simp) large
        obtain ⟨z, hz⟩ := unonempty
        let T : Finset V := {z}
        have pColour : ∀ v ∈ P, f v = i := fun v hv => aColour v (hPA hv)
        have tColour : ∀ v ∈ T, f v ≠ i := by
          intro v hv
          have vz : v = z := by simpa [T] using hv
          simpa only [vz] using uColour z hz
        have ec : (P ∪ T).card = r := by
          rw [card_union_of_disjoint (fibre_disjoint f i pColour tColour),
            hPc, show T.card = 1 by simp [T]]
          omega
        have sub : P ∪ T ⊆ S := union_subset (hPA.trans aS) (by
          intro v hv
          have vz : v = z := by simpa [T] using hv
          simpa only [vz] using uS hz)
        have legal := (mem_filter.mp (allEdges
          (mem_powersetCard.mpr ⟨sub, ec⟩))).2.2 i P T rfl
          pColour tColour (by omega)
        rcases legal with h | h
        · simpa [T] using h.1
        · simpa [T] using h.1
      · have small : A.card ≤ r-2 := by omega
        apply links i A.card twoA small
        apply clique_projects f (L i A.card) (by omega) (by omega)
        refine ⟨U, (by omega : U.card = k-A.card), ?_⟩
        intro T hT
        obtain ⟨sub, tc⟩ := mem_powersetCard.mp hT
        have tColour : ∀ v ∈ T, f v ≠ i := fun v hv => uColour v (sub hv)
        have ec : (A ∪ T).card = r := by
          rw [card_union_of_disjoint (fibre_disjoint f i aColour tColour), tc]
          omega
        have legal := (mem_filter.mp (allEdges (mem_powersetCard.mpr
          ⟨union_subset aS (sub.trans uS), ec⟩))).2.2 i A T rfl
          aColour tColour twoA
        rcases legal with h | h
        · have zero : T.card = 0 := by simp [h.1]
          omega
        · exact h.2

/-- The ordinary injective blow-up remains a subfamily. -/
theorem lift_subset (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V))
    (r : ℕ) : liftFamily f H r ⊆ family f H L I r := by
  classical
  intro e he
  obtain ⟨sz, inj, edge⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨sz, fun _ => edge, ?_⟩
  intro i A T eq aColour _ twoA
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have xE : x ∈ e := eq ▸ mem_union.mpr (Or.inl hx)
  have yE : y ∈ e := eq ▸ mem_union.mpr (Or.inl hy)
  exact (ne (inj xE yE ((aColour x hx).trans (aColour y hy).symm))).elim

/-- Any monochromatic internal r-edge of size at least two is admitted. -/
theorem internal_mem (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V))
    {r : ℕ} (hr : 2 ≤ r) {e : Finset V} {i : W} (ec : e.card = r)
    (hi : e ∈ I i) (mono : ∀ x ∈ e, f x = i) :
    e ∈ family f H L I r := by
  classical
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ec⟩, ?_, ?_⟩
  · intro inj
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < e.card by omega)
    exact (ne (inj hx hy ((mono x hx).trans (mono y hy).symm))).elim
  · intro j A T eq aColour tColour twoA
    obtain ⟨x, hx, _, _, _⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have xe : x ∈ e := eq ▸ mem_union.mpr (Or.inl hx)
    have ji : j = i := (aColour x hx).symm.trans (mono x xe)
    subst j
    have empty : T = ∅ := by
      by_contra h
      obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr h
      have ye : y ∈ e := eq ▸ mem_union.mpr (Or.inr hy)
      exact tColour y hy (mono y ye)
    exact Or.inl ⟨empty, hi⟩

/-- A fibre of arbitrary multiplicity and its injective lower-rank
companions form an admissible edge. The competing partition can only
have the same repeated colour, since its other vertices are injective. -/
theorem mixed_mem (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V))
    {r : ℕ} {i : W} {A T : Finset V}
    (ec : (A ∪ T).card = r)
    (aColour : ∀ x ∈ A, f x = i) (tColour : ∀ x ∈ T, f x ≠ i)
    (twoA : 2 ≤ A.card) (twoT : 2 ≤ T.card)
    (hlink : T ∈ liftFamily f (L i A.card) (r-A.card)) :
    A ∪ T ∈ family f H L I r := by
  classical
  have tinj : Set.InjOn f (T : Set V) := (mem_filter.mp hlink).2.1
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ec⟩, ?_, ?_⟩
  · intro inj
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have xe : x ∈ A ∪ T := mem_union.mpr (Or.inl hx)
    have ye : y ∈ A ∪ T := mem_union.mpr (Or.inl hy)
    exact (ne (inj xe ye ((aColour x hx).trans (aColour y hy).symm))).elim
  · intro j B U eq bColour uColour twoB
    have ji : j = i := by
      by_contra diff
      have bT : B ⊆ T := by
        intro x hx
        have xe : x ∈ A ∪ T := eq ▸ mem_union.mpr (Or.inl hx)
        rcases mem_union.mp xe with ha | ht
        · exact (diff ((bColour x hx).symm.trans (aColour x ha))).elim
        · exact ht
      obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < B.card by omega)
      exact ne (tinj (bT hx) (bT hy) ((bColour x hx).trans (bColour y hy).symm))
    subst j
    have ba : B = A := by
      ext x
      constructor
      · intro hx
        have xe : x ∈ A ∪ T := eq ▸ mem_union.mpr (Or.inl hx)
        rcases mem_union.mp xe with ha | ht
        · exact ha
        · exact (tColour x ht (bColour x hx)).elim
      · intro hx
        have xe : x ∈ B ∪ U := eq.symm ▸ mem_union.mpr (Or.inl hx)
        rcases mem_union.mp xe with hb | hu
        · exact hb
        · exact (uColour x hu (aColour x hx)).elim
    have ut : U = T := by
      ext x
      constructor
      · intro hx
        have xe : x ∈ A ∪ T := eq ▸ mem_union.mpr (Or.inr hx)
        rcases mem_union.mp xe with ha | ht
        · exact (uColour x hx (aColour x ha)).elim
        · exact ht
      · intro hx
        have xe : x ∈ B ∪ U := eq.symm ▸ mem_union.mpr (Or.inr hx)
        rcases mem_union.mp xe with hb | hu
        · exact (tColour x hx (bColour x hb)).elim
        · exact hu
    rw [ba, ut]
    exact Or.inr ⟨twoT, hlink⟩

end FleetHelpers.MultiplicityLink

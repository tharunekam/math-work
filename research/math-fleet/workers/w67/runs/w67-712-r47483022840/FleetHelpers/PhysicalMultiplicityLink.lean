import FleetHelpers.MultiplicityLink

/-! Physical companion links in the simultaneous-multiplicity construction.
The link may use clone labels rather than the base colour map. This allows
two repeated colours when both physical links accept the opposite fibre.
Candidate source; official compiler replay is still required. -/

namespace FleetHelpers.PhysicalMultiplicityLink

open Finset FleetHelpers.Blowup

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]

/-- A repeated colour is inspected with its entire fibre in the edge.
Mixed edges must have at least two companion vertices in an actual
physical lower-rank link. Monochromatic edges instead use an internal family. -/
noncomputable def family (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset V)) (I : W → Finset (Finset V))
    (r : ℕ) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard r).filter fun e =>
    (Set.InjOn f (e : Set V) → e.image f ∈ H) ∧
    ∀ i (A T : Finset V), A ∪ T = e →
      (∀ x ∈ A, f x = i) → (∀ x ∈ T, f x ≠ i) → 2 ≤ A.card →
      (T = ∅ ∧ e ∈ I i) ∨
        (2 ≤ T.card ∧ T ∈ L i A.card)

theorem uniform (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset V)) (I : W → Finset (Finset V))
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
    (L : W → ℕ → Finset (Finset V)) (I : W → Finset (Finset V))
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

/-- Links obtained by projection to a small type set are clique-free, even
when many vertices of one original colour have distinct types. -/
theorem type_link_free {Q : Type*} [Fintype Q] [DecidableEq Q]
    (g : V → Q) {p l : ℕ} (hp : 2 ≤ p) (hl : p ≤ l)
    (few : Fintype.card Q < l) :
    ¬ (liftFamily g ((univ : Finset Q).powersetCard p) p).ContainsCompleteHypergraph p l := by
  classical
  intro hc
  obtain ⟨S, sz, _⟩ := clique_projects g ((univ : Finset Q).powersetCard p) hp hl hc
  have bound : S.card ≤ Fintype.card Q := by
    simpa only [card_univ] using card_le_card (subset_univ S)
  omega

/-- A partition into a full colour fibre and its complement is unique. -/
omit [Fintype V] [DecidableEq W] in
private theorem partition_unique (f : V → W) (i : W)
    {A T B U : Finset V} (eq : B ∪ U = A ∪ T)
    (ha : ∀ x ∈ A, f x = i) (ht : ∀ x ∈ T, f x ≠ i)
    (hb : ∀ x ∈ B, f x = i) (hu : ∀ x ∈ U, f x ≠ i) :
    B = A ∧ U = T := by
  constructor
  · ext x
    constructor
    · intro hx
      have xe : x ∈ A ∪ T := eq ▸ mem_union.mpr (Or.inl hx)
      rcases mem_union.mp xe with h | h
      · exact h
      · exact (ht x h (hb x hx)).elim
    · intro hx
      have xe : x ∈ B ∪ U := eq.symm ▸ mem_union.mpr (Or.inl hx)
      rcases mem_union.mp xe with h | h
      · exact h
      · exact (hu x h (ha x hx)).elim
  · ext x
    constructor
    · intro hx
      have xe : x ∈ A ∪ T := eq ▸ mem_union.mpr (Or.inr hx)
      rcases mem_union.mp xe with h | h
      · exact (hu x hx (ha x h)).elim
      · exact h
    · intro hx
      have xe : x ∈ B ∪ U := eq.symm ▸ mem_union.mpr (Or.inr hx)
      rcases mem_union.mp xe with h | h
      · exact (ht x hx (hb x h)).elim
      · exact h

/-- The two-repeat edge is admitted if each repeated colour sees the full
other fibre in its own physical lower-rank link. -/
theorem two_fibre_mem (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset V)) (I : W → Finset (Finset V))
    {r : ℕ} {i j : W} (ij : i ≠ j) {A T : Finset V}
    (ec : (A ∪ T).card = r)
    (ha : ∀ x ∈ A, f x = i) (ht : ∀ x ∈ T, f x = j)
    (twoA : 2 ≤ A.card) (twoT : 2 ≤ T.card)
    (leftLink : T ∈ L i A.card) (rightLink : A ∈ L j T.card) :
    A ∪ T ∈ family f H L I r := by
  classical
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ec⟩, ?_, ?_⟩
  · intro inj
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    have xe : x ∈ A ∪ T := mem_union.mpr (Or.inl hx)
    have ye : y ∈ A ∪ T := mem_union.mpr (Or.inl hy)
    exact (ne (inj xe ye ((ha x hx).trans (ha y hy).symm))).elim
  · intro c B U eq hb hu twoB
    obtain ⟨x, hx, _, _, _⟩ := one_lt_card.mp (show 1 < B.card by omega)
    have xe : x ∈ A ∪ T := eq ▸ mem_union.mpr (Or.inl hx)
    rcases mem_union.mp xe with xa | xt
    · have ci : c = i := (hb x hx).symm.trans (ha x xa)
      subst c
      have hn : ∀ v ∈ T, f v ≠ i := fun v hv h => ij (h.symm.trans (ht v hv))
      obtain ⟨rfl,rfl⟩ := partition_unique f i eq ha hn hb hu
      exact Or.inr ⟨twoT,leftLink⟩
    · have cj : c = j := (hb x hx).symm.trans (ht x xt)
      subst c
      have hn : ∀ v ∈ A, f v ≠ j := fun v hv h => ij ((ha v hv).symm.trans h)
      have eq' : B ∪ U = T ∪ A := eq.trans (union_comm A T)
      obtain ⟨rfl,rfl⟩ := partition_unique f j eq' ht hn hb hu
      exact Or.inr ⟨twoA,rightLink⟩

/-- All previous ordinary-link families are special cases of the physical
construction, so the new clique exclusion does not require a new axiom. -/
theorem ordinary_eq (f : V → W) (H : Finset (Finset W))
    (L : W → ℕ → Finset (Finset W)) (I : W → Finset (Finset V)) (r : ℕ) :
    FleetHelpers.MultiplicityLink.family f H L I r =
      family f H (fun i s => liftFamily f (L i s) (r-s)) I r := by
  rfl

end FleetHelpers.PhysicalMultiplicityLink

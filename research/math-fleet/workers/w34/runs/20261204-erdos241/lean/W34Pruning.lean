import W34MixedTriples

/-!
# Deficits and pruning for mixed signed atoms

The generic cover lemmas retain only blocks wholly disjoint from the bad-label
set. Exact block and pair capacities are explicit inputs, not conclusions of this
module. The atom support agrees with the two-tag representation in W34MixedTriples.
-/

open scoped BigOperators

namespace W34Pruning

open W34MixedTriples

/-- The three underlying labels of a mixed signed atom. -/
def atomLabels : Atom → Finset ℕ
  | .inl t => {t.1, t.2.1, t.2.2}
  | .inr t => {t.1, t.2.1, t.2.2}

/-- Labels carrying a positive sign in a mixed atom. -/
def positiveLabels : Atom → Finset ℕ
  | .inl t => {t.2.1, t.2.2}
  | .inr t => {t.1}

/-- Labels carrying a negative sign in a mixed atom. -/
def negativeLabels : Atom → Finset ℕ
  | .inl t => {t.1}
  | .inr t => {t.2.1, t.2.2}

/-- The unsigned support is the union of the two signed supports. -/
theorem atomLabels_eq_union (a : Atom) :
    atomLabels a = positiveLabels a ∪ negativeLabels a := by
  cases a with
  | inl t =>
    ext i
    simp only [atomLabels, positiveLabels, negativeLabels,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  | inr t =>
    ext i
    simp only [atomLabels, positiveLabels, negativeLabels,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

/-- Every atom in the proper universe has exactly three labels in the ambient set. -/
theorem atomLabels_mem_universe {A : Finset ℕ} {a : Atom}
    (ha : a ∈ universeAtoms A) :
    atomLabels a ⊆ A ∧ (atomLabels a).card = 3 := by
  have hTriple (t : Triple) (ht : t ∈ properDomain A) :
      ({t.1, t.2.1, t.2.2} : Finset ℕ) ⊆ A ∧
        ({t.1, t.2.1, t.2.2} : Finset ℕ).card = 3 := by
    rcases mem_properDomain.mp ht with ⟨hx, hy, hc, hxy, hcx, hcy⟩
    constructor
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hc
      · exact hx
      · exact hy
    · simp [hcx, hcy, ne_of_lt hxy]
  cases a with
  | inl t =>
    exact hTriple t (by simpa only [universeAtoms, Finset.inl_mem_disjSum] using ha)
  | inr t =>
    exact hTriple t (by simpa only [universeAtoms, Finset.inr_mem_disjSum] using ha)

/-- An atom of a block uses only labels of that block. -/
theorem atomLabels_subset_block {P Q : Finset ℕ} {a : Atom}
    (ha : a ∈ blockAtoms P Q) :
    atomLabels a ⊆ P ∪ Q := by
  cases a with
  | inl t =>
    have ht : t ∈ blockDomain P Q := by
      simpa only [blockAtoms, Finset.inl_mem_disjSum] using ha
    rcases mem_blockDomain.mp ht with ⟨hx, hy, hc, hxy⟩
    intro i hi
    simp only [atomLabels, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inr hc)
    · exact Finset.mem_union.mpr (Or.inl hx)
    · exact Finset.mem_union.mpr (Or.inl hy)
  | inr t =>
    have ht : t ∈ blockDomain Q P := by
      simpa only [blockAtoms, Finset.inr_mem_disjSum] using ha
    rcases mem_blockDomain.mp ht with ⟨hx, hy, hc, hxy⟩
    intro i hi
    simp only [atomLabels, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl hc)
    · exact Finset.mem_union.mpr (Or.inr hx)
    · exact Finset.mem_union.mpr (Or.inr hy)

/-- Double counting incidences for any fixed-size support map. -/
theorem sum_incident_card
    {α ι : Type*} [DecidableEq ι]
    (A : Finset ι) (X : Finset α) (labels : α → Finset ι) (k : ℕ)
    (hsub : ∀ a ∈ X, labels a ⊆ A)
    (hcard : ∀ a ∈ X, (labels a).card = k) :
    (∑ i ∈ A, (X.filter (fun a => i ∈ labels a)).card) = X.card * k := by
  calc
    _ = ∑ i ∈ A, ∑ a ∈ X, if i ∈ labels a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ a ∈ X, ∑ i ∈ A, if i ∈ labels a then 1 else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ _a ∈ X, k := by
      apply Finset.sum_congr rfl
      intro a ha
      have hFilter : A.filter (fun i => i ∈ labels a) = labels a := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsub a ha h, h⟩⟩
      calc
        _ = (A.filter (fun i => i ∈ labels a)).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = k := by rw [hFilter, hcard a ha]
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

/-- In particular, the sum of uncovered mixed-atom degrees is three times the deficit. -/
theorem sum_atom_degrees {A : Finset ℕ} {X : Finset Atom}
    (hX : X ⊆ universeAtoms A) :
    (∑ i ∈ A, (X.filter (fun a => i ∈ atomLabels a)).card) = 3 * X.card := by
  calc
    _ = X.card * 3 :=
      sum_incident_card A X atomLabels 3
        (fun a ha => (atomLabels_mem_universe (hX ha)).1)
        (fun a ha => (atomLabels_mem_universe (hX ha)).2)
    _ = _ := by ring

/-- Removing blocks can uncover only old deficits or atoms of removed incident blocks. -/
theorem uncovered_degree_le_removed_sum
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (X Y : Finset α) (F G : Finset β)
    (atoms : β → Finset α) (labels : α → Finset ι)
    (blockLabels : β → Finset ι) (i : ι)
    (hYX : Y ⊆ X)
    (hsupport : ∀ b ∈ F, ∀ a ∈ atoms b, labels a ⊆ blockLabels b) :
    ((Y \ G.biUnion atoms).filter (fun a => i ∈ labels a)).card ≤
      ((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)).card +
        ∑ b ∈ (F \ G).filter (fun b => i ∈ blockLabels b),
          ((atoms b).filter (fun a => i ∈ labels a)).card := by
  let R := (F \ G).filter (fun b => i ∈ blockLabels b)
  have hSub :
      (Y \ G.biUnion atoms).filter (fun a => i ∈ labels a) ⊆
        ((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)) ∪
          R.biUnion (fun b => (atoms b).filter (fun a => i ∈ labels a)) := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haNew, hi⟩
    rcases Finset.mem_sdiff.mp haNew with ⟨haY, haG⟩
    by_cases haF : a ∈ F.biUnion atoms
    · rcases Finset.mem_biUnion.mp haF with ⟨b, hbF, hab⟩
      have hbG : b ∉ G := by
        intro hb
        exact haG (Finset.mem_biUnion.mpr ⟨b, hb, hab⟩)
      apply Finset.mem_union.mpr
      right
      apply Finset.mem_biUnion.mpr
      refine ⟨b, ?_, Finset.mem_filter.mpr ⟨hab, hi⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hbF, hbG⟩, hsupport b hbF a hab hi⟩
    · exact Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hYX haY, haF⟩, hi⟩))
  calc
    _ ≤ (((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)) ∪
        R.biUnion (fun b => (atoms b).filter (fun a => i ∈ labels a))).card :=
      Finset.card_le_card hSub
    _ ≤ ((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)).card +
        (R.biUnion (fun b => (atoms b).filter (fun a => i ∈ labels a))).card :=
      Finset.card_union_le _ _
    _ ≤ _ := add_le_add le_rfl Finset.card_biUnion_le

/-- A uniform incident-atom capacity bounds the loss by the number of removed incident blocks. -/
theorem uncovered_degree_le_removed_card
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (X Y : Finset α) (F G : Finset β)
    (atoms : β → Finset α) (labels : α → Finset ι)
    (blockLabels : β → Finset ι) (i : ι) (k : ℕ)
    (hYX : Y ⊆ X)
    (hsupport : ∀ b ∈ F, ∀ a ∈ atoms b, labels a ⊆ blockLabels b)
    (hcap : ∀ b ∈ F, ((atoms b).filter (fun a => i ∈ labels a)).card ≤ k) :
    ((Y \ G.biUnion atoms).filter (fun a => i ∈ labels a)).card ≤
      ((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)).card +
        ((F \ G).filter (fun b => i ∈ blockLabels b)).card * k := by
  calc
    _ ≤ ((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)).card +
        ∑ b ∈ (F \ G).filter (fun b => i ∈ blockLabels b),
          ((atoms b).filter (fun a => i ∈ labels a)).card :=
      uncovered_degree_le_removed_sum X Y F G atoms labels blockLabels i hYX hsupport
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ _b ∈ (F \ G).filter (fun b => i ∈ blockLabels b), k := by
          apply Finset.sum_le_sum
          intro b hb
          exact hcap b (Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1).1
        _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

/-- Every removed incident block contains a bad label, so a pair-incidence union covers it. -/
theorem removed_incident_card_le_pair_sum
    {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    (F : Finset β) (blockLabels : β → Finset ι) (B : Finset ι) (i : ι) :
    ((F \ F.filter (fun b => Disjoint (blockLabels b) B)).filter
      (fun b => i ∈ blockLabels b)).card ≤
        ∑ j ∈ B, (F.filter (fun b => i ∈ blockLabels b ∧ j ∈ blockLabels b)).card := by
  have hSub :
      (F \ F.filter (fun b => Disjoint (blockLabels b) B)).filter
        (fun b => i ∈ blockLabels b) ⊆
          B.biUnion (fun j => F.filter (fun b => i ∈ blockLabels b ∧ j ∈ blockLabels b)) := by
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbRemoved, hi⟩
    rcases Finset.mem_sdiff.mp hbRemoved with ⟨hbF, hbNot⟩
    have hBad : ∃ j ∈ B, j ∈ blockLabels b := by
      by_contra hNone
      apply hbNot
      apply Finset.mem_filter.mpr
      refine ⟨hbF, Finset.disjoint_left.mpr ?_⟩
      intro j hjBlock hjBad
      exact hNone ⟨j, hjBad, hjBlock⟩
    rcases hBad with ⟨j, hjB, hjBlock⟩
    exact Finset.mem_biUnion.mpr
      ⟨j, hjB, Finset.mem_filter.mpr ⟨hbF, hi, hjBlock⟩⟩
  exact (Finset.card_le_card hSub).trans Finset.card_biUnion_le

/-- Pair-capacity inequalities can be summed before dividing, avoiding natural subtraction. -/
theorem removed_incident_mul_le
    {β ι : Type*} [DecidableEq β] [DecidableEq ι]
    (F : Finset β) (blockLabels : β → Finset ι) (B : Finset ι)
    (i : ι) (k c : ℕ)
    (hpair : ∀ j ∈ B,
      k * (F.filter (fun b => i ∈ blockLabels b ∧ j ∈ blockLabels b)).card ≤ c) :
    k * ((F \ F.filter (fun b => Disjoint (blockLabels b) B)).filter
      (fun b => i ∈ blockLabels b)).card ≤ B.card * c := by
  calc
    _ ≤ k * (∑ j ∈ B,
        (F.filter (fun b => i ∈ blockLabels b ∧ j ∈ blockLabels b)).card) :=
      Nat.mul_le_mul_left k (removed_incident_card_le_pair_sum F blockLabels B i)
    _ = ∑ j ∈ B,
        k * (F.filter (fun b => i ∈ blockLabels b ∧ j ∈ blockLabels b)).card := by
      rw [Finset.mul_sum]
    _ ≤ ∑ _j ∈ B, c := Finset.sum_le_sum hpair
    _ = _ := Finset.sum_const_nat (fun _ _ => rfl)

/-- With capacities nine and 5(m-2)/3, all-good-block pruning costs at most 15(m-2)|B|. -/
theorem pruning_loss_from_pair_capacities
    {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (X Y : Finset α) (F : Finset β)
    (atoms : β → Finset α) (labels : α → Finset ι)
    (blockLabels : β → Finset ι) (B : Finset ι) (i : ι) (m : ℕ)
    (hYX : Y ⊆ X)
    (hsupport : ∀ b ∈ F, ∀ a ∈ atoms b, labels a ⊆ blockLabels b)
    (hcap : ∀ b ∈ F, ((atoms b).filter (fun a => i ∈ labels a)).card ≤ 9)
    (hpair : ∀ j ∈ B,
      3 * (F.filter (fun b => i ∈ blockLabels b ∧ j ∈ blockLabels b)).card ≤
        5 * (m - 2)) :
    ((Y \ (F.filter (fun b => Disjoint (blockLabels b) B)).biUnion atoms).filter
      (fun a => i ∈ labels a)).card ≤
        ((X \ F.biUnion atoms).filter (fun a => i ∈ labels a)).card +
          15 * (m - 2) * B.card := by
  have hFirst := uncovered_degree_le_removed_card X Y F
    (F.filter (fun b => Disjoint (blockLabels b) B))
    atoms labels blockLabels i 9 hYX hsupport hcap
  have hPairs := removed_incident_mul_le F blockLabels B i 3 (5 * (m - 2)) hpair
  nlinarith

end W34Pruning

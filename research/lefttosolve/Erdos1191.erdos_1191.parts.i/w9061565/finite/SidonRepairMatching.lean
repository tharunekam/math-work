import SidonInsertion

namespace SidonRepairMatching

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- I m is the finite family of obstructions hit by deleting the mark m. -/
def Covers (E : Finset α) (I : ℕ → Finset α) (D : Finset ℕ) : Prop :=
  ∀ e ∈ E, ∃ m ∈ D, e ∈ I m

/-- Each selected deletion covers two obstructions and the selected pairs are disjoint. -/
def Matching (I : ℕ → Finset α) (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, (I m).card = 2) ∧ (M : Set ℕ).PairwiseDisjoint I

private noncomputable def assign (E : Finset α) (I : ℕ → Finset α) (D : Finset ℕ)
    (hc : Covers E I D) (e : α) : ℕ :=
  if he : e ∈ E then Classical.choose (hc e he) else 0

private theorem assign_spec {E : Finset α} {I : ℕ → Finset α} {D : Finset ℕ}
    (hc : Covers E I D) {e : α} (he : e ∈ E) :
    assign E I D hc e ∈ D ∧ e ∈ I (assign E I D hc e) := by
  simpa [assign, he] using Classical.choose_spec (hc e he)

theorem matching_of_cover {E : Finset α} {I : ℕ → Finset α} {D : Finset ℕ}
    (hc : Covers E I D) (degree : ∀ m ∈ D, (I m).card ≤ 2) :
    ∃ M ⊆ D, Matching I M ∧ E.card ≤ D.card + M.card := by
  classical
  let f := assign E I D hc
  let F (m : ℕ) := E.filter (fun e => f e = m)
  let M := D.filter (fun m => (F m).card = 2)
  have hMD : M ⊆ D := Finset.filter_subset _ _
  have Fsub (m : ℕ) : F m ⊆ I m := by
    intro e he
    obtain ⟨he', hfm⟩ := Finset.mem_filter.mp he
    change assign E I D hc e = m at hfm
    exact hfm ▸ (assign_spec hc he').2
  have Ffull (m : ℕ) (hm : m ∈ M) : F m = I m := by
    apply Finset.eq_of_subset_of_card_le (Fsub m)
    have hd := degree m (hMD hm)
    have hs := (Finset.mem_filter.mp hm).2
    omega
  have matched : Matching I M := by
    constructor
    · intro m hm
      rw [← Ffull m hm]
      exact (Finset.mem_filter.mp hm).2
    · intro m hm n hn hne
      change Disjoint (I m) (I n)
      rw [← Ffull m hm, ← Ffull n hn]
      apply Finset.disjoint_left.mpr
      intro e he h'e
      exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp h'e).2)
  have mapinto : (E : Set α).MapsTo f D := fun _ he => (assign_spec hc he).1
  have hsum : E.card = ∑ m ∈ D, (F m).card := Finset.card_eq_sum_card_fiberwise mapinto
  have small (m : ℕ) (hm : m ∈ D \ M) : (F m).card ≤ 1 := by
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hm
    have hle := (Finset.card_le_card (Fsub m)).trans (degree m hd)
    have hne : (F m).card ≠ 2 := fun h => hn (Finset.mem_filter.mpr ⟨hd, h⟩)
    omega
  have part : (∑ m ∈ M, (F m).card) = M.card * 2 := by
    calc
      _ = ∑ _m ∈ M, (2 : ℕ) := Finset.sum_congr rfl (fun m hm => (Finset.mem_filter.mp hm).2)
      _ = _ := by simp
  have rest : (∑ m ∈ D \ M, (F m).card) ≤ (D \ M).card := by
    calc
      _ ≤ ∑ _m ∈ D \ M, (1 : ℕ) := Finset.sum_le_sum small
      _ = _ := by simp
  have whole := Finset.sum_sdiff hMD (f := fun m => (F m).card)
  have count := Finset.card_sdiff_add_card_eq_card hMD
  exact ⟨M, hMD, matched, by omega⟩

theorem cover_of_matching {E : Finset α} {I : ℕ → Finset α} {P M : Finset ℕ}
    (available : Covers E I P) (inside : ∀ m ∈ P, I m ⊆ E)
    (hMP : M ⊆ P) (matched : Matching I M) :
    ∃ D ⊆ P, Covers E I D ∧ D.card + M.card ≤ E.card := by
  classical
  let B := M.biUnion I
  let R := E \ B
  let f := assign E I P available
  let D := M ∪ R.image f
  have hBE : B ⊆ E := by
    intro e he
    obtain ⟨m, hm, he'⟩ := Finset.mem_biUnion.mp he
    exact inside m (hMP hm) he'
  have hRE : R ⊆ E := Finset.sdiff_subset
  have hDP : D ⊆ P := by
    intro m hm
    rcases Finset.mem_union.mp hm with hh | hh
    · exact hMP hh
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hh
      exact (assign_spec available (hRE he)).1
  have cover : Covers E I D := by
    intro e he
    by_cases hB : e ∈ B
    · obtain ⟨m, hm, hi⟩ := Finset.mem_biUnion.mp hB
      exact ⟨m, Finset.mem_union_left _ hm, hi⟩
    · have hr : e ∈ R := Finset.mem_sdiff.mpr ⟨he, hB⟩
      exact ⟨f e, Finset.mem_union_right _ (Finset.mem_image_of_mem f hr), (assign_spec available he).2⟩
  have countB : B.card = M.card * 2 := by
    calc
      _ = ∑ m ∈ M, (I m).card := Finset.card_biUnion matched.2
      _ = ∑ _m ∈ M, (2 : ℕ) := Finset.sum_congr rfl matched.1
      _ = _ := by simp
  have countR : R.card + B.card = E.card := Finset.card_sdiff_add_card_eq_card hBE
  have countD : D.card ≤ M.card + R.card := (Finset.card_union_le M (R.image f)).trans
    (Nat.add_le_add_left Finset.card_image_le _)
  exact ⟨D, hDP, cover, by omega⟩

/-- For any finite family hit at most twice by a permitted mark, the exact
minimum number of deletions plus the maximum matching size equals its cardinality. -/
theorem exact_cover_matching (E : Finset α) (I : ℕ → Finset α) (P : Finset ℕ)
    (available : Covers E I P) (inside : ∀ m ∈ P, I m ⊆ E)
    (degree : ∀ m ∈ P, (I m).card ≤ 2) :
    ∃ D ⊆ P, Covers E I D ∧ ∃ M ⊆ P, Matching I M ∧
      E.card = D.card + M.card ∧
      (∀ D' ⊆ P, Covers E I D' → D.card ≤ D'.card) ∧
      (∀ M' ⊆ P, Matching I M' → M'.card ≤ M.card) := by
  classical
  let CP (k : ℕ) := ∃ D ⊆ P, Covers E I D ∧ D.card = k
  have cp : ∃ k, CP k := ⟨_, P, Finset.Subset.rfl, available, rfl⟩
  obtain ⟨D, hDP, hc, hd⟩ := Nat.find_spec cp
  have smallest (D' : Finset ℕ) (hD' : D' ⊆ P) (hh : Covers E I D') : D.card ≤ D'.card := by
    rw [hd]
    exact Nat.find_min' cp (show CP D'.card from ⟨D', hD', hh, rfl⟩)
  let MP (k : ℕ) := ∃ M ⊆ P, Matching I M ∧ P.card - M.card = k
  have emptyM : Matching I ∅ := by simp [Matching]
  have mp : ∃ k, MP k := ⟨_, ∅, Finset.empty_subset _, emptyM, rfl⟩
  obtain ⟨M, hMP, hm, hd'⟩ := Nat.find_spec mp
  have largest (M' : Finset ℕ) (hM' : M' ⊆ P) (hh : Matching I M') : M'.card ≤ M.card := by
    have hy := Nat.find_min' mp (show MP (P.card-M'.card) from ⟨M', hM', hh, rfl⟩)
    have h₁ := Finset.card_le_card hMP
    have h₂ := Finset.card_le_card hM'
    omega
  obtain ⟨M₁, hM₁, hm₁, bound₁⟩ := matching_of_cover hc (fun m h => degree m (hDP h))
  obtain ⟨D₂, hD₂, hc₂, bound₂⟩ := cover_of_matching available inside hMP hm
  have low := smallest D₂ hD₂ hc₂
  have high := largest M₁ (fun m h => hDP (hM₁ h)) hm₁
  exact ⟨D, hDP, hc, M, hMP, hm, by omega, smallest, largest⟩

open SidonInsertion (Row Valid Incident)

def hitRows (E : Finset Row) (m : ℕ) : Finset Row := E.filter (Incident m)

/-- A shared mark labels a directed adjacency from the row in which it is
the singleton to its unique recipient, the row in which it is a summand. -/
theorem shared_mark_orients {S : Set ℕ} (sid : IsSidon S) {x m : ℕ}
    (hx : x ∉ S) (hm : m ∈ S) {r v : Row}
    (hr : Valid S x r) (hv : Valid S x v) (hne : r ≠ v)
    (h₁ : Incident m r) (h₂ : Incident m v) :
    (r.a = m ∧ (v.b = m ∨ v.c = m)) ∨ (v.a = m ∧ (r.b = m ∨ r.c = m)) := by
  rcases h₁ with ha | hbc <;> rcases h₂ with hav | hbcv
  · exact (hne (SidonInsertion.singleton_rows_eq sid hr hv (ha.trans hav.symm))).elim
  · exact Or.inl ⟨ha, hbcv⟩
  · exact Or.inr ⟨hav, hbc⟩
  · exact (hne (SidonInsertion.partner_rows_eq sid hx hm hr hv hbc hbcv)).elim

/-- The minimum cost to hit a finite family of regular Sidon insertion
collisions is its cardinality minus the size of a maximum matching. -/
theorem sidon_regular_matching {S : Set ℕ} (sid : IsSidon S) {x : ℕ} (hx : x ∉ S)
    (E : Finset Row) (valid : ∀ r ∈ E, Valid S x r)
    (P : Finset ℕ) (old : ∀ m ∈ P, m ∈ S) (available : Covers E (hitRows E) P) :
    ∃ D ⊆ P, Covers E (hitRows E) D ∧ ∃ M ⊆ P, Matching (hitRows E) M ∧
      E.card = D.card + M.card ∧
      (∀ D' ⊆ P, Covers E (hitRows E) D' → D.card ≤ D'.card) ∧
      (∀ M' ⊆ P, Matching (hitRows E) M' → M'.card ≤ M.card) :=
  exact_cover_matching E (hitRows E) P available (fun _ _ => Finset.filter_subset _ _)
    (fun m hm => SidonInsertion.degree_le_two sid hx (old m hm) E valid)

end SidonRepairMatching

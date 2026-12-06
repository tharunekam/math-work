import Mathlib

namespace RamseyProtectedPairPunctures

variable {ι : Type*} [DecidableEq ι]

/-- Two endpoint-matching inequalities, with protected slots removed from
the intersections of deleted vertex classes. -/
theorem protected_floor (D E F H : Finset ι) (a b g : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hH : H ⊆ D) (hHE : Disjoint H E) (hHF : Disjoint H F)
    (hu : g ≤ a + (D ∩ F).card) (hv : g ≤ b + (D ∩ E).card) :
    3 * g + H.card ≤ a + b + D.card + E.card + F.card + 1 := by
  have hde : D ∩ E ⊆ E := Finset.inter_subset_right
  have hdf : D ∩ F ⊆ F := Finset.inter_subset_right
  have hdisE : Disjoint H (D ∩ E) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp hHE hi (Finset.mem_inter.mp hj).2
  have hdisF : Disjoint H (D ∩ F) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp hHF hi (Finset.mem_inter.mp hj).2
  have hsubE : H ∪ (D ∩ E) ⊆ D := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hH hi
    · exact (Finset.mem_inter.mp hi).1
  have hsubF : H ∪ (D ∩ F) ⊆ D := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hH hi
    · exact (Finset.mem_inter.mp hi).1
  have h1 := Finset.card_le_card hsubE
  have h2 := Finset.card_le_card hsubF
  rw [Finset.card_union_of_disjoint hdisE] at h1
  rw [Finset.card_union_of_disjoint hdisF] at h2
  have h3 := Finset.card_le_card hde
  have h4 := Finset.card_le_card hdf
  omega

/-- At the lower cost, both endpoints and precisely a common set of
whole slots are removed, in addition to the protected t vertices. -/
theorem protected_equality (D E F H : Finset ι) (a b g : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hH : H ⊆ D) (hHE : Disjoint H E) (hHF : Disjoint H F)
    (hu : g ≤ a + (D ∩ F).card) (hv : g ≤ b + (D ∩ E).card)
    (hc : a + b + D.card + E.card + F.card < 3 * g + H.card) :
    a = 1 ∧ b = 1 ∧ E = F ∧ D = H ∪ E ∧ E.card + 1 = g := by
  have hde : D ∩ E ⊆ E := Finset.inter_subset_right
  have hdf : D ∩ F ⊆ F := Finset.inter_subset_right
  have hdisE : Disjoint H (D ∩ E) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp hHE hi (Finset.mem_inter.mp hj).2
  have hdisF : Disjoint H (D ∩ F) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact Finset.disjoint_left.mp hHF hi (Finset.mem_inter.mp hj).2
  have hsubE : H ∪ (D ∩ E) ⊆ D := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hH hi
    · exact (Finset.mem_inter.mp hi).1
  have hsubF : H ∪ (D ∩ F) ⊆ D := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hH hi
    · exact (Finset.mem_inter.mp hi).1
  have h1 := Finset.card_le_card hsubE
  have h2 := Finset.card_le_card hsubF
  rw [Finset.card_union_of_disjoint hdisE] at h1
  rw [Finset.card_union_of_disjoint hdisF] at h2
  have h3 := Finset.card_le_card hde
  have h4 := Finset.card_le_card hdf
  have ha' : a = 1 := by omega
  have hb' : b = 1 := by omega
  have he : E.card + 1 = g := by omega
  have hf : F.card + 1 = g := by omega
  have hde' : D ∩ E = E := Finset.eq_of_subset_of_card_le hde (by omega)
  have hdf' : D ∩ F = F := Finset.eq_of_subset_of_card_le hdf (by omega)
  have hUE : H ∪ (D ∩ E) = D := by
    apply Finset.eq_of_subset_of_card_le hsubE
    rw [Finset.card_union_of_disjoint hdisE]
    omega
  have hUF : H ∪ (D ∩ F) = D := by
    apply Finset.eq_of_subset_of_card_le hsubF
    rw [Finset.card_union_of_disjoint hdisF]
    omega
  rw [hde'] at hUE
  rw [hdf'] at hUF
  have hEF : E = F := by
    ext i
    constructor
    · intro hi
      have hdi : i ∈ D := by
        rw [← hUE]
        exact Finset.mem_union.mpr (Or.inr hi)
      rw [← hUF] at hdi
      rcases Finset.mem_union.mp hdi with hh | hh
      · exact False.elim (Finset.disjoint_left.mp hHE hh hi)
      · exact hh
    · intro hi
      have hdi : i ∈ D := by
        rw [← hUF]
        exact Finset.mem_union.mpr (Or.inr hi)
      rw [← hUE] at hdi
      rcases Finset.mem_union.mp hdi with hh | hh
      · exact False.elim (Finset.disjoint_left.mp hHF hh hi)
      · exact hh
  exact ⟨ha', hb', hEF, hUE.symm, he⟩

/-- A slot is bad when its full surviving pair can coexist with a
choice from every protected pair. This formulation detects exactly
the two local obstructions: opposite arcs and a directed triangle. -/
def Bad (arc : ι → ι → Prop) (H : Finset ι) (i : ι) : Prop :=
  (∀ j ∈ H, j ≠ i → ¬ (arc i j ∧ arc j i)) ∧
  (∀ j ∈ H, ∀ l ∈ H, j ≠ i → l ≠ i → j ≠ l →
    ¬ (arc i j ∧ arc j l ∧ arc l i))

def Compatible (arc : ι → ι → Prop) (H : Finset ι) (i : ι) : Prop :=
  ∃ X Y : Finset ι, X ∪ Y = H.erase i ∧ Disjoint X Y ∧
    (∀ j ∈ X, ¬ arc j i) ∧ (∀ j ∈ Y, ¬ arc i j) ∧
    (∀ j ∈ X, ∀ l ∈ Y, ¬ arc j l)

theorem compatible_iff_bad (arc : ι → ι → Prop) (H : Finset ι) (i : ι)
    (hsemi : ∀ j ∈ H, j ≠ i → arc i j ∨ arc j i) :
    Compatible arc H i ↔ Bad arc H i := by
  classical
  constructor
  · rintro ⟨X,Y,hXY,hd,hX,hY,hcross⟩
    have hcover : ∀ j ∈ H, j ≠ i → j ∈ X ∨ j ∈ Y := by
      intro j hj hji
      have hm : j ∈ H.erase i := Finset.mem_erase.mpr ⟨hji,hj⟩
      rw [← hXY] at hm
      exact Finset.mem_union.mp hm
    constructor
    · intro j hj hji harcs
      rcases hcover j hj hji with hx | hy
      · exact hX j hx harcs.2
      · exact hY j hy harcs.1
    · intro j hj l hl hji hli hjl harcs
      have hx : j ∈ X := by
        rcases hcover j hj hji with hx | hy
        · exact hx
        · exact False.elim (hY j hy harcs.1)
      have hy : l ∈ Y := by
        rcases hcover l hl hli with hx | hy
        · exact False.elim (hX l hx harcs.2.2)
        · exact hy
      exact hcross j hx l hy harcs.2.1
  · rintro ⟨hopp,htri⟩
    let X := (H.erase i).filter (fun j => arc i j)
    let Y := (H.erase i).filter (fun j => ¬ arc i j)
    have hXY : X ∪ Y = H.erase i := by
      ext j
      simp only [X,Y,Finset.mem_union,Finset.mem_filter]
      tauto
    have hd : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro j hj hl
      exact (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hj).2
    refine ⟨X,Y,hXY,hd,?_,?_,?_⟩
    · intro j hj hji
      obtain ⟨hjm,hij⟩ := Finset.mem_filter.mp hj
      obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hjm
      exact hopp j hh hne ⟨hij,hji⟩
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro j hj l hl hjl
      obtain ⟨hjm,hij⟩ := Finset.mem_filter.mp hj
      obtain ⟨hlm,hnil⟩ := Finset.mem_filter.mp hl
      obtain ⟨hjne,hjh⟩ := Finset.mem_erase.mp hjm
      obtain ⟨hlne,hlh⟩ := Finset.mem_erase.mp hlm
      have hli : arc l i := (hsemi l hlh hlne).resolve_left hnil
      have hne : j ≠ l := by
        intro he
        subst l
        exact hnil hij
      exact htri j hjh l hlh hjne hlne hne ⟨hij,hjl,hli⟩

#print axioms protected_floor
#print axioms protected_equality
#print axioms compatible_iff_bad

end RamseyProtectedPairPunctures

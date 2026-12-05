import Mathlib

open Finset

namespace W64.PairPalette

private theorem matching_region_sum {V : Type*} [DecidableEq V]
    (S : Finset (Finset V)) (R : Finset V)
    (apart : ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint e f) :
    (∑ e ∈ S, (e ∩ R).card) ≤ R.card := by
  classical
  have dis : (S : Set (Finset V)).PairwiseDisjoint (fun e => e ∩ R) := by
    intro e he f hf diff
    exact (apart e he f hf diff).mono inter_subset_left inter_subset_left
  rw [← card_biUnion dis]
  apply card_le_card
  intro x hx
  obtain ⟨e,_,inside⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp inside).2

private theorem matching_region_counts {V : Type*} [DecidableEq V]
    (X Z : Finset (Finset V)) (B O : Finset V) (separate : Disjoint X Z)
    (apart : ∀ e ∈ X ∪ Z, ∀ f ∈ X ∪ Z, e ≠ f → Disjoint e f)
    (hit : ∀ e ∈ X, (e ∩ B).Nonempty ∧ (e ∩ O).Nonempty)
    (inside : ∀ e ∈ Z, e ⊆ O ∧ e.card = 2) :
    X.card ≤ B.card ∧ X.card + 2 * Z.card ≤ O.card := by
  classical
  have count (R : Finset V) (allHit : ∀ e ∈ X, (e ∩ R).Nonempty) :
      X.card ≤ ∑ e ∈ X, (e ∩ R).card := calc
    X.card = ∑ _e ∈ X, 1 := by simp
    _ ≤ _ := sum_le_sum (fun e he => card_pos.mpr (allHit e he))
  have b := matching_region_sum X B
    (fun e he f hf => apart e (mem_union_left _ he) f (mem_union_left _ hf))
  have o := matching_region_sum (X ∪ Z) O apart
  rw [sum_union separate] at o
  have z : (∑ e ∈ Z, (e ∩ O).card) = 2 * Z.card := calc
    _ = ∑ _e ∈ Z, 2 := by
      apply sum_congr rfl
      intro e he
      rw [inter_eq_left.mpr (inside e he).1, (inside e he).2]
    _ = _ := by simp [Nat.mul_comm]
  rw [z] at o
  exact ⟨(count B fun e he => (hit e he).1).trans b,
    (Nat.add_le_add_right (count O fun e he => (hit e he).2) _).trans o⟩

/-- If each blocker's missed edges are a matching, three times the
number of edges outside their common core is at most twice the number
of ground points outside their intersection. -/
theorem two_matching_cover_bound {n : ℕ} (P : Finset (Finset (Fin n))) (B C : Finset (Fin n))
    (pair : ∀ e ∈ P, e.card = 2)
    (capB : ∀ e ∈ P, (e ∩ B).card ≤ 1) (capC : ∀ e ∈ P, (e ∩ C).card ≤ 1)
    (missB : ∀ e ∈ P, Disjoint e B → ∀ f ∈ P, Disjoint f B → e ≠ f → Disjoint e f)
    (missC : ∀ e ∈ P, Disjoint e C → ∀ f ∈ P, Disjoint f C → e ≠ f → Disjoint e f) :
    3 * (P.card - (P.filter fun e => (e ∩ B).Nonempty ∧ (e ∩ C).Nonempty).card)
      ≤ 2 * (n - (B ∩ C).card) := by
  classical
  let A := P.filter fun e => (e ∩ B).Nonempty
  let N := P.filter fun e => ¬ (e ∩ B).Nonempty
  let K := A.filter fun e => (e ∩ C).Nonempty
  let X := A.filter fun e => ¬ (e ∩ C).Nonempty
  let Y := N.filter fun e => (e ∩ C).Nonempty
  let Z := N.filter fun e => ¬ (e ∩ C).Nonempty
  let O : Finset (Fin n) := univ \ (B ∪ C)
  have xdata (e) (h : e ∈ X) : e ∈ P ∧ (e ∩ B).Nonempty ∧ Disjoint e C :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp (mem_filter.mp h).1).2,
      Classical.byContradiction fun sep => (mem_filter.mp h).2 (not_disjoint_iff_nonempty_inter.mp sep)⟩
  have ydata (e) (h : e ∈ Y) : e ∈ P ∧ (e ∩ C).Nonempty ∧ Disjoint e B :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2,
      Classical.byContradiction fun sep => (mem_filter.mp (mem_filter.mp h).1).2 (not_disjoint_iff_nonempty_inter.mp sep)⟩
  have zdata (e) (h : e ∈ Z) : e ∈ P ∧ Disjoint e B ∧ Disjoint e C :=
    ⟨(mem_filter.mp (mem_filter.mp h).1).1,
      Classical.byContradiction fun sep => (mem_filter.mp (mem_filter.mp h).1).2 (not_disjoint_iff_nonempty_inter.mp sep),
      Classical.byContradiction fun sep => (mem_filter.mp h).2 (not_disjoint_iff_nonempty_inter.mp sep)⟩
  have inside (e) (he : e ∈ Z) : e ⊆ O ∧ e.card = 2 := by
    obtain ⟨ep,eb,ec⟩ := zdata e he
    refine ⟨?_,pair e ep⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim
      (disjoint_left.mp eb hx) (disjoint_left.mp ec hx)⟩
  have side (e D E : Finset (Fin n)) (ep : e ∈ P) (sparse : (e ∩ D).card ≤ 1)
      (meets : (e ∩ D).Nonempty) (avoids : Disjoint e E) :
      (e ∩ (D \ E)).Nonempty ∧ (e ∩ (univ \ (D ∪ E))).Nonempty := by
    obtain ⟨x,hx⟩ := meets
    obtain ⟨xe,xd⟩ := mem_inter.mp hx
    have sz := card_sdiff_add_card_inter e D
    rw [pair e ep] at sz
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (e \ D).card by omega)
    obtain ⟨ye,yd⟩ := mem_sdiff.mp hy
    exact ⟨⟨x,mem_inter.mpr ⟨xe,mem_sdiff.mpr ⟨xd,disjoint_left.mp avoids xe⟩⟩⟩,
      y,mem_inter.mpr ⟨ye,mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim yd
        (disjoint_left.mp avoids ye)⟩⟩⟩
  have xz : Disjoint X Z := by
    apply disjoint_left.mpr
    intro e he hz
    exact not_disjoint_iff_nonempty_inter.mpr (xdata e he).2.1 (zdata e hz).2.1
  have yz : Disjoint Y Z := by
    apply disjoint_left.mpr
    intro e he hz
    exact not_disjoint_iff_nonempty_inter.mpr (ydata e he).2.1 (zdata e hz).2.2
  have onX (e) (he : e ∈ X ∪ Z) : e ∈ P ∧ Disjoint e C := by
    rcases mem_union.mp he with h | h
    · exact ⟨(xdata e h).1,(xdata e h).2.2⟩
    · exact ⟨(zdata e h).1,(zdata e h).2.2⟩
  have onY (e) (he : e ∈ Y ∪ Z) : e ∈ P ∧ Disjoint e B := by
    rcases mem_union.mp he with h | h
    · exact ⟨(ydata e h).1,(ydata e h).2.2⟩
    · exact ⟨(zdata e h).1,(zdata e h).2.1⟩
  have xb := matching_region_counts X Z (B \ C) O xz
    (fun e he f hf => missC e (onX e he).1 (onX e he).2 f (onX f hf).1 (onX f hf).2)
    (fun e he => side e B C (xdata e he).1 (capB e (xdata e he).1)
      (xdata e he).2.1 (xdata e he).2.2) inside
  have yb := matching_region_counts Y Z (C \ B) O yz
    (fun e he f hf => missB e (onY e he).1 (onY e he).2 f (onY f hf).1 (onY f hf).2)
    (fun e he => by
      simpa only [O,union_comm C B] using side e C B (ydata e he).1 (capC e (ydata e he).1)
        (ydata e he).2.1 (ydata e he).2.2) inside
  have p : A.card + N.card = P.card := P.card_filter_add_card_filter_not (fun e => (e ∩ B).Nonempty)
  have a : K.card + X.card = A.card := A.card_filter_add_card_filter_not (fun e => (e ∩ C).Nonempty)
  have t : Y.card + Z.card = N.card := N.card_filter_add_card_filter_not (fun e => (e ∩ C).Nonempty)
  have core : (P.filter fun e => (e ∩ B).Nonempty ∧ (e ∩ C).Nonempty) = K := by
    ext e
    simp only [K,A,mem_filter,and_assoc]
  have hO : O.card + (B ∪ C).card = n := by
    simpa only [O,card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (B ∪ C))
  have hI := card_union_add_card_inter B C
  have hB := card_sdiff_add_card_inter B C
  have hC := card_sdiff_add_card_inter C B
  rw [inter_comm C B] at hC
  obtain ⟨xB,xO⟩ := xb
  obtain ⟨yC,yO⟩ := yb
  rw [core]
  omega

end W64.PairPalette

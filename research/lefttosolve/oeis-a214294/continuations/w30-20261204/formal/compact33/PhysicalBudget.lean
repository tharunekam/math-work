import Compact33

/-! Exact hole counts in the nine physical regions, before any symmetry choice. -/
namespace Packing33Pilot.Budget

theorem trichotomy_count {α : Type*} [DecidableEq α]
    (H : Finset α) (f : α → Nat) (k : Nat) :
    (H.filter (fun p => f p < k)).card + (H.filter (fun p => f p = k)).card +
      (H.filter (fun p => k < f p)).card = H.card := by
  let A := H.filter (fun p => f p < k)
  let B := H.filter (fun p => f p = k)
  let C := H.filter (fun p => k < f p)
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h1 := (Finset.mem_filter.mp hp).2
    have h2 := (Finset.mem_filter.mp hq).2
    omega
  have abc : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h2 := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp hp with hl | hm
    · have h1 := (Finset.mem_filter.mp hl).2
      omega
    · have h1 := (Finset.mem_filter.mp hm).2
      omega
  have all : A ∪ B ∪ C = H := by
    ext p
    simp only [A,B,C,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hp
      by_cases hlt : f p < k
      · exact Or.inl (Or.inl ⟨hp,hlt⟩)
      · by_cases heq : f p = k
        · exact Or.inl (Or.inr ⟨hp,heq⟩)
        · exact Or.inr ⟨hp,by omega⟩
  change A.card+B.card+C.card=H.card
  rw [←Finset.card_union_of_disjoint ab,←Finset.card_union_of_disjoint abc,all]

def ofHoles (H : Tile) : Counts :=
  let n := H.filter (fun p => p.1 < 16)
  let m := H.filter (fun p => p.1 = 16)
  let s := H.filter (fun p => 16 < p.1)
  ⟨(n.filter (fun p => p.2 < 16)).card,
   (n.filter (fun p => p.2 = 16)).card,
   (n.filter (fun p => 16 < p.2)).card,
   (m.filter (fun p => p.2 < 16)).card,
   (m.filter (fun p => p.2 = 16)).card,
   (m.filter (fun p => 16 < p.2)).card,
   (s.filter (fun p => p.2 < 16)).card,
   (s.filter (fun p => p.2 = 16)).card,
   (s.filter (fun p => 16 < p.2)).card⟩

theorem top_count (H : Tile) :
    (ofHoles H).nw+(ofHoles H).north+(ofHoles H).ne =
      (H.filter (fun p => p.1 < 16)).card := by
  simpa only [ofHoles] using
    trichotomy_count (H.filter (fun p => p.1 < 16)) (fun p => p.2) 16

theorem middle_row_count (H : Tile) :
    (ofHoles H).west+(ofHoles H).center+(ofHoles H).east =
      (H.filter (fun p => p.1 = 16)).card := by
  simpa only [ofHoles] using
    trichotomy_count (H.filter (fun p => p.1 = 16)) (fun p => p.2) 16

theorem bottom_count (H : Tile) :
    (ofHoles H).sw+(ofHoles H).south+(ofHoles H).se =
      (H.filter (fun p => 16 < p.1)).card := by
  simpa only [ofHoles] using
    trichotomy_count (H.filter (fun p => 16 < p.1)) (fun p => p.2) 16

theorem left_count (H : Tile) :
    (ofHoles H).nw+(ofHoles H).west+(ofHoles H).sw =
      (H.filter (fun p => p.2 < 16)).card := by
  simpa only [ofHoles,Finset.filter_filter,and_comm] using
    trichotomy_count (H.filter (fun p => p.2 < 16)) (fun p => p.1) 16

theorem middle_column_count (H : Tile) :
    (ofHoles H).north+(ofHoles H).center+(ofHoles H).south =
      (H.filter (fun p => p.2 = 16)).card := by
  simpa only [ofHoles,Finset.filter_filter,and_comm] using
    trichotomy_count (H.filter (fun p => p.2 = 16)) (fun p => p.1) 16

theorem right_count (H : Tile) :
    (ofHoles H).ne+(ofHoles H).east+(ofHoles H).se =
      (H.filter (fun p => 16 < p.2)).card := by
  simpa only [ofHoles,Finset.filter_filter,and_comm] using
    trichotomy_count (H.filter (fun p => 16 < p.2)) (fun p => p.1) 16

theorem total_ofHoles (H : Tile) : total (ofHoles H) = H.card := by
  have n := top_count H
  have m := middle_row_count H
  have s := bottom_count H
  have all := trichotomy_count H (fun p => p.1) 16
  unfold total
  omega

theorem cap_split_of_holes (H : Tile) (fourteen : H.card=14)
    (corners : cornersAtLeastTwo (ofHoles H))
    (caps : capsAtLeast (ofHoles H) 5) :
    hasCap (ofHoles H) 5 ∨
      (capsAtLeast (ofHoles H) 6 ∧ hasCap (ofHoles H) 6) ∨ sevenShape (ofHoles H) := by
  exact complete_cap_split (ofHoles H) ((total_ofHoles H).trans fourteen) corners caps

theorem seven_no_cross (H : Tile) (shape : sevenShape (ofHoles H)) :
    ∀ p ∈ H, p.1 ≠ 16 ∧ p.2 ≠ 16 := by
  rcases shape with ⟨hn,hw,hc,he,hs,_⟩
  have rzero : (H.filter (fun p => p.1=16)).card=0 := by
    have eq := middle_row_count H
    omega
  have czero : (H.filter (fun p => p.2=16)).card=0 := by
    have eq := middle_column_count H
    omega
  have re := Finset.card_eq_zero.mp rzero
  have ce := Finset.card_eq_zero.mp czero
  intro p hp
  constructor
  · intro eq
    have member : p ∈ H.filter (fun p => p.1=16) := Finset.mem_filter.mpr ⟨hp,eq⟩
    rw [re] at member
    exact Finset.notMem_empty p member
  · intro eq
    have member : p ∈ H.filter (fun p => p.2=16) := Finset.mem_filter.mpr ⟨hp,eq⟩
    rw [ce] at member
    exact Finset.notMem_empty p member

end Packing33Pilot.Budget

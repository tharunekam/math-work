import HCBackReads
import ReverseColumnFloor

namespace TableauFleet

def HCWestWritten (xs : List Cell) (z : Cell) : Prop :=
  ∃ i j, z = (i,j+1) ∧ HCWestIn i j xs

theorem HCBackTrace.start_mem {p a : Cell} {xs : List Cell} (h : HCBackTrace p a xs) :
    a ∈ xs := by obtain ⟨rest,rfl⟩ := h.head; simp

theorem HCBackTrace.pivot_le_member {p a z : Cell} {xs : List Cell}
    (tr : HCBackTrace p a xs) (hz : z ∈ xs) : p.1 ≤ z.1 ∧ p.2 ≤ z.2 := by
  induction tr with
  | done =>
    have he := List.mem_singleton.mp hz
    subst z
    exact ⟨le_rfl,le_rfl⟩
  | @step a b ys e tail ih =>
    rcases List.mem_cons.mp hz with rfl | ht
    · exact (HCBackTrace.step e tail).pivot_le
    · exact ih ht

theorem hcUndo_source_untouched {p a b y z : Cell} {xs : List Cell}
    (tr : HCBackTrace p b xs) (ab : a = hcRight b ∨ a = hcDown b) (yz : z = hcRight y ∨ z = hcDown y) (hz : z ∈ xs)
    (t : HCGrid) : hcUndoEdge a b t y = t y := by
  have bnd := tr.le_start z hz
  have bz : hcRank z ≤ hcRank b := by unfold hcRank; omega
  have yr := hcGridEdge_rank yz
  exact hcUndoEdge_lower ab t y (by omega)

/-- Exact possible origins of an output entry. A nonspecial entry shifts
only once along a path, horizontally with weight minus one or vertically
with weight plus one. -/
theorem hcUndoPath_sources {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (t : HCGrid) (z : Cell) :
    (z = p ∧ hcUndoPath xs t z = t a) ∨
    (z ∉ xs ∧ hcUndoPath xs t z = t z) ∨
    (∃ b ∈ xs, z = hcRight b ∧ HCWestWritten xs z ∧ hcUndoPath xs t z = t b - 1) ∨
    (∃ b ∈ xs, z ∈ xs ∧ z = hcDown b ∧ hcUndoPath xs t z = t b + 1) := by
  induction tr generalizing t with
  | done => by_cases h : z = p
            · exact Or.inl ⟨h,by simp [hcUndoPath,h]⟩
            · exact Or.inr (Or.inl ⟨by simp [h],rfl⟩)
  | @step a b ys edge tail ih =>
    have e : a = hcRight b ∨ a = hcDown b := edge
    have bmem := tail.start_mem
    let next := hcUndoEdge a b t
    rw [hcUndoPath_peel tail]
    rcases ih next with ⟨zp,h⟩ | ⟨free,h⟩ | ⟨c,hc,zc,w,h⟩ | ⟨c,hc,zh,zc,h⟩
    · exact Or.inl ⟨zp,by simpa [next,hcUndoEdge] using h⟩
    · by_cases za : z = a
      · subst z
        rcases edge with rfl | rfl
        · right; right; left
          refine ⟨b,List.mem_cons_of_mem _ bmem,rfl,?_,?_⟩
          · obtain ⟨rest,rfl⟩ := tail.head
            exact ⟨b.1,b.2,rfl,HCWestIn.here rest⟩
          · simpa only [next,hcUndoRight_value] using h
        · right; right; right
          exact ⟨b,List.mem_cons_of_mem _ bmem,(by simp),rfl,by simpa only [next,hcUndoDown_value] using h⟩
      · have zb : z ≠ b := fun he => free (he.symm ▸ bmem)
        exact Or.inr (Or.inl ⟨by simp [za,free],by simpa [next,hcUndoEdge,za,zb] using h⟩)
    · have zh : z ∈ ys := by
        obtain ⟨i,j,hpos,west⟩ := w
        exact hpos.symm ▸ west.high_mem
      have same := hcUndo_source_untouched tail e (Or.inl zc) zh t
      obtain ⟨i,j,hpos,west⟩ := w
      exact Or.inr (Or.inr (Or.inl ⟨c,List.mem_cons_of_mem _ hc,zc,
        ⟨i,j,hpos,HCWestIn.later a west⟩,by simpa only [next,same] using h⟩))
    · have same := hcUndo_source_untouched tail e (Or.inr zc) zh t
      exact Or.inr (Or.inr (Or.inr ⟨c,List.mem_cons_of_mem _ hc,List.mem_cons_of_mem _ zh,zc,
        by simpa only [next,same] using h⟩))

theorem HCBackTrace.undo_pivot {p origin : Cell} {path : List Cell}
    (tr : HCBackTrace p origin path) (t : HCGrid) : hcUndoPath path t p = t origin := by
  induction tr generalizing t with
  | done => rfl
  | @step a b xs edge tail ih =>
    rw [hcUndoPath_peel tail, ih]
    simp [hcUndoEdge]

end TableauFleet

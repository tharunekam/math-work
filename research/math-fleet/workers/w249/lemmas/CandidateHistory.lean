import ShiftedCandidates
import UnshiftedCandidates

namespace TableauFleet

theorem hcShiftedCandidate_history {μ : YoungDiagram} {t : HCGrid} {p a old : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k old = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : old.1 < a.1)
    (ha : a ∈ μ) {f : ℕ → ℕ} (selected_floor : HCAboveFloor f xs)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1)
      (old.1+1,old.2+1) = some path ∧ HCAboveFloor (hcAdvanceFloor f p xs) path := by
  obtain ⟨out,done,wall⟩ := hcShiftedCandidate_reaches hx hy order height ha strict
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  refine ⟨out,done,?_⟩
  intro z hz
  obtain ⟨_,lo,hi,row⟩ := wall z hz
  exact hcAdvance_inside tr selected_floor lo hi row

theorem hcSameColumn_history {μ : YoungDiagram} {t : HCGrid} {p a b : Cell} {n : ℕ}
    {xs : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hb : b ∈ μ) (hc : b.2=p.2) (hr : p.1+1 ≤ b.1)
    {f : ℕ → ℕ} (selected_floor : HCAboveFloor f xs) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) b = some path ∧
      HCAboveFloor (hcAdvanceFloor f p xs) path := by
  have selected := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨out,done⟩ := hcBackPath_sameColumn μ (hcUndoPath xs t) (hcDown p) b hb hc hr
  have current := hcBackPath_trace _ _ _ _ _ _ done
  refine ⟨out,done,?_⟩
  intro z hz
  have bounds := current.outward.bounds_at (List.mem_reverse.mpr hz)
  change p.1+1 ≤ z.1 ∧ p.2 ≤ z.2 ∧ z.1 ≤ b.1 ∧ z.2 ≤ b.2 at bounds
  have eq : z.2=p.2 := by omega
  have base := (hcColumnFloor_cuts selected).1 p.2 le_rfl
  rw [hcAdvanceFloor,eq,base]
  exact max_le ((selected_floor p selected.pivot_mem).trans (by omega)) bounds.1

/-- A mark set is covered if every marked cell lies above the current
allowed boundary. Previously covered marks stay covered, and a new west
edge contributes its eastern endpoint. -/
def HCMarksCovered (marked : Set Cell) (f : ℕ → ℕ) : Prop :=
  ∀ c ∈ marked, c.1 < f c.2

theorem hcCovered_disjoint {marked : Set Cell} {f : ℕ → ℕ} {xs : List Cell}
    (cover : HCMarksCovered marked f) (path : HCAboveFloor f xs) :
    ∀ c ∈ xs, c ∉ marked := by
  intro c hc hm
  exact (Nat.not_lt_of_ge (path c hc)) (cover c hm)

theorem hcCovered_advance {marked : Set Cell} {f : ℕ → ℕ} {p a : Cell} {xs : List Cell}
    (cover : HCMarksCovered marked f) (tr : HCBackTrace p a xs) :
    HCMarksCovered (marked ∪ {c | ∃ i j, c=(i,j+1) ∧ HCWestIn i j xs})
      (hcAdvanceFloor f p xs) := by
  intro c hm
  rcases hm with old | ⟨i,j,rfl,edge⟩
  · exact (cover c old).trans_le (le_max_left _ _)
  · exact hcWest_excluded tr edge

end TableauFleet

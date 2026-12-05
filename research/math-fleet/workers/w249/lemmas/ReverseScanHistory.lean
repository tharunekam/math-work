import CandidateHistory
import ReverseHookAdvance
import HCOutputContent

namespace TableauFleet

/-- Everything needed from earlier pivots in the current column. Each
eligible start is the genuine encoded position of its hook offset. -/
def HCPivotData (μ : YoungDiagram) (k : ℕ) (p : Cell) (t h : HCGrid) : Prop :=
  ∃ (marked : Set Cell) (f : ℕ → ℕ), HCOCBounds μ.cells k p.2 marked t ∧
    HCMarksCovered marked f ∧
    (∀ d path, hcCandidatePath μ.cells t h p d path → HCAboveFloor f path) ∧
    ∃ path, hcPickPath μ.cells t h p = some path

theorem hcCandidatesAbove_after_pick {μ : YoungDiagram} {t h : HCGrid} {p a : Cell}
    {xs : List Cell} {f : ℕ → ℕ}
    (picked : hcPickPath μ.cells t h p = some xs)
    (hx : hcBackPath μ.cells t p (μ.cells.card+1) a = some xs) (ha : a ∈ μ)
    (base : HCAboveFloor f xs)
    (before : ∀ d q, hcCandidatePath μ.cells t h p d q → HCAboveFloor f q)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (c : Cell) (q : List Cell)
    (now : hcCandidatePath μ.cells (hcUndoPath xs t) (hcUnrecordGrid p a h) (hcDown p) c q) :
    HCAboveFloor (hcAdvanceFloor f p xs) q := by
  have choose (u : Cell) (eq : hcHookStart (hcUnrecordGrid p a h) (hcDown p) c = u)
      (res : ∃ z, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) u = some z ∧
        HCAboveFloor (hcAdvanceFloor f p xs) z) : HCAboveFloor (hcAdvanceFloor f p xs) q := by
    obtain ⟨z, hz, high⟩ := res
    have key := now.2.2
    rw [eq] at key
    exact (Option.some.inj (hz.symm.trans key)) ▸ high
  rcases hcEnrolled_after_unrecord now.1 with zero | shifted | same
  · exact choose c zero.2.2.2 (hcSameColumn_history hx (hcColumnOrder_mem.mp now.1.1)
      now.1.2.1 now.1.2.2.1 base)
  · obtain ⟨d,height,enrolled,eq⟩ := shifted
    obtain ⟨ys,old,order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 d enrolled
    exact choose _ eq (hcShiftedCandidate_history hx old.2.2 order height ha base strict)
  · obtain ⟨height,enrolled,eq⟩ := same
    obtain ⟨ys,old,order⟩ := (hcPickPath_minimum μ.cells t h p xs picked).2 c enrolled
    exact choose _ eq (hcUnshiftedCandidate_history hx old.2.2 order height old.2.1 base
      (before c ys old) strict)

theorem hcPivotData_first {μ : YoungDiagram} {k j : ℕ} {t h : HCGrid}
    (cell : (0,j) ∈ μ) (admissible : HCHookAdmissible μ h)
    (bounds : HCOCBounds μ.cells k j ∅ t) : HCPivotData μ k (0,j) t h := by
  refine ⟨∅, fun _ => 0, bounds, ?_, ?_, hcPickPath_firstRow t j cell admissible⟩
  · intro c hc; exact False.elim hc
  · intro d q _ c _; exact Nat.zero_le _

end TableauFleet

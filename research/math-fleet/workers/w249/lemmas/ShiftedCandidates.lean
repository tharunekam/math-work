import ReverseColumnFloor
import ReverseCandidateOrder

namespace TableauFleet

/-- Any path vertex already east of a cut bounds that cut's crossing row. -/
theorem hcColumnFloor_le_vertex {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    {z : Cell} (hz : z ∈ xs) {k : ℕ} (hk : k ≤ z.2) :
    hcColumnFloor p xs k ≤ z.1+1 := by
  induction tr with
  | done =>
    have he := List.mem_singleton.mp hz
    subst z
    rfl
  | @step a b tail dir htail ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      have bound := (hcColumnFloor_cuts (HCBackTrace.step dir htail)).2.1 (a.2+1)
          (Nat.lt_succ_self _)
      have mono := hcColumnFloor_mono p (a::tail) (show k ≤ a.2+1 by omega)
      omega
    · have bound := (htail.le_start z hm).2
      have stop : ¬ b.2 < k := by omega
      obtain ⟨t,rfl⟩ := htail.head
      change hcColumnFloor p (b::t) k + (if b.1 < a.1 ∧ b.2 < k then 1 else 0) ≤ _
      simpa [stop] using ih hm

/-- If a nonpositive hook above the selected source moves down one row
and right one column, its new start belongs to the Young diagram and lies
on the permitted side of the previous path's barrier. -/
theorem hcShiftedCandidate_safe {μ : YoungDiagram} {t : HCGrid} {p a old : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k old = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : old.1 < a.1)
    (ha : a ∈ μ) :
    (old.1+1,old.2+1) ∈ μ ∧ old.2+1 ≤ a.2 ∧ hcColumnFloor p xs (old.2+1) ≤ old.1+1 := by
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨z,hz,east,north⟩ := hcEarlier_path_east hx hy order height
  have col := (tr.le_start z hz).2
  have floor := hcColumnFloor_le_vertex tr hz (k := old.2+1) (by omega)
  have safeCol : old.2+1 ≤ a.2 := by omega
  exact ⟨μ.up_left_mem (by omega) safeCol ha, safeCol, floor.trans (Nat.succ_le_succ north)⟩

/-- Such a shifted candidate is guaranteed a successful real reverse trace
to the next cell of the pivot column; all its vertices satisfy the floor. -/
theorem hcShiftedCandidate_reaches {μ : YoungDiagram} {t : HCGrid} {p a old : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k old = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : old.1 < a.1)
    (ha : a ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1)
        (old.1+1,old.2+1) = some path ∧
      ∀ z ∈ path, z ∈ μ ∧ p.2 ≤ z.2 ∧ z.2 ≤ a.2 ∧ hcColumnFloor p xs z.2 ≤ z.1 := by
  have tr := hcBackPath_trace _ _ _ _ _ _ hx
  obtain ⟨hm,ec,fr⟩ := hcShiftedCandidate_safe hx hy order height ha
  have pj := (hcBackPath_trace _ _ _ _ _ _ hy).pivot_le.2
  have limit := hcRank_succ_le_card hm
  exact hcBackPath_in_barrier (hcBarrier_after_path tr t strict) (μ.cells.card+1)
    (old.1+1,old.2+1) hm (by change p.2 ≤ old.2+1; omega) ec fr (by omega)

end TableauFleet

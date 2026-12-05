import HookContentAbovePath

/-! # An earlier hook mark shifted northwest has an east witness on the new path -/

namespace TableauFleet

def hcSwap (c : Cell) : Cell := (c.2,c.1)

theorem HCBackTrace.swap_axes {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    HCBackTrace (hcSwap p) (hcSwap a) (xs.map hcSwap) := by
  induction tr with
  | done => exact .done
  | step edge _ ih =>
    apply HCBackTrace.step _ ih
    rcases edge with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem HCWestIn.low_mem {i j : ℕ} {xs : List Cell} (e : HCWestIn i j xs) :
    (i,j) ∈ xs := by
  induction e with
  | here => simp
  | later a _ ih => exact List.mem_cons_of_mem a ih

private theorem hcSwap_back_mem {xs : List Cell} {q : Cell} (h : q ∈ xs.map hcSwap) :
    hcSwap q ∈ xs := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact hz

/-- A monotone trace from row p.1 to row a.1 crosses each intervening row
by a vertical edge with both endpoints at the same column. -/
theorem HCBackTrace.crosses_row {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs)
    (r : ℕ) (lower : p.1 < r) (upper : r ≤ a.1) :
    ∃ j, (r-1,j) ∈ xs ∧ (r,j) ∈ xs := by
  obtain ⟨j,west,_⟩ := (hcColumnFloor_cuts tr.swap_axes).2.2 r lower upper
  have hh := hcSwap_back_mem west.high_mem
  have hl := hcSwap_back_mem west.low_mem
  have pos : r-1+1 = r := by omega
  exact ⟨j,hl,by simpa only [hcSwap,pos] using hh⟩

/-- If the hook recorder shifts an old mark (r,l) to (r-1,l-1), and this
new mark is strictly above the forward endpoint, the new forward path
contains a cell strictly east of the mark in exactly row r-1. -/
theorem hcShifted_east_witness (shape : YoungDiagram) (t : HCGrid)
    (oldPivot newPivot oldMark newEnd : Cell) (oldPath newPath : List Cell)
    (old : HCComparedTrace shape.cells t oldPivot oldMark oldPath)
    (oldSupport : ∀ z ∈ oldPath, z ∈ shape.cells)
    (tr : HCBackTrace newPivot newEnd newPath)
    (visited : ∀ z ∈ newPath, ∃ n, (hcForwardWalk shape.cells n t newPivot).2 = z)
    (newMem : newPivot ∈ shape.cells)
    (consecutive : newPivot.1+1 = oldPivot.1) (sameCol : newPivot.2 = oldPivot.2)
    (strictCol : oldPivot.2 < oldMark.2) (shifted : oldMark.1-1 < newEnd.1) :
    ∃ z ∈ newPath, oldMark.2-1 < z.2 ∧ z.1 = oldMark.1-1 := by
  have rp := old.trace.pivot_le.1
  have before : newPivot.1 < oldMark.1 := by omega
  have reached : oldMark.1 ≤ newEnd.1 := by omega
  obtain ⟨j,above,below⟩ := tr.crosses_row oldMark.1 before reached
  have leftPivot : oldPivot.2 ≤ j := by
    obtain ⟨n,eq⟩ := visited _ below
    have h := (hcWalk_preserves shape.cells n t newPivot newMem).2.2.1
    rw [eq] at h
    change newPivot.2 ≤ j at h
    omega
  have passed : oldMark.2 ≤ j := by
    by_contra! earlier
    obtain ⟨i,west,_⟩ := (hcColumnFloor_cuts old.trace).2.2 (j+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at west
    have maxRow := (old.trace.le_start _ west.high_mem).1
    change i ≤ oldMark.1 at maxRow
    obtain ⟨n,eq⟩ := visited _ below
    have atCol : (hcForwardWalk shape.cells n t newPivot).2.2 = j := congrArg Prod.snd eq
    have barrier := hcForward_strictly_above_old_west shape t oldPivot oldMark oldPath
      old oldSupport (by omega) newPivot consecutive sameCol newMem n i j west atCol
    rw [eq] at barrier
    change oldMark.1 < i at barrier
    omega
  exact ⟨(oldMark.1-1,j), above, by change oldMark.2-1 < j; omega, rfl⟩

end TableauFleet

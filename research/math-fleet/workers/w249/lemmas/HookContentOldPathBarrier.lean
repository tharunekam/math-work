import HookContentForwardBarrier
import HCOwnPathBarrier

/-! # Horizontal comparisons certified by an actual older backward path -/

namespace TableauFleet

/-- The orientation at every edge retains its actual local comparison. -/
inductive HCComparedTrace (s : Finset Cell) (t : HCGrid) (p : Cell) : Cell → List Cell → Prop
  | done : HCComparedTrace s t p p [p]
  | west {a b : Cell} {xs : List Cell} (shape : a = hcRight b)
      (dir : hcBackDir s t p a = .right) (tail : HCComparedTrace s t p b xs) :
      HCComparedTrace s t p a (a :: xs)
  | north {a b : Cell} {xs : List Cell} (shape : a = hcDown b)
      (dir : hcBackDir s t p a = .down) (tail : HCComparedTrace s t p b xs) :
      HCComparedTrace s t p a (a :: xs)

theorem HCComparedTrace.trace {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (h : HCComparedTrace s t p a xs) : HCBackTrace p a xs := by
  induction h with
  | done => exact .done
  | west sh _ _ ih => exact .step (Or.inl sh) ih
  | north sh _ _ ih => exact .step (Or.inr sh) ih

theorem HCComparedTrace.reads {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (tr : HCComparedTrace s t p a xs) : HCBackReads s t p a xs := by
  induction tr with
  | done => exact .done
  | west sh dir _ ih =>
    subst_vars
    exact .west dir ih
  | north sh dir _ ih =>
    subst_vars
    exact .north dir ih

theorem HCBackReads.compared {s : Finset Cell} {t : HCGrid} {p a : Cell} {xs : List Cell}
    (reads : HCBackReads s t p a xs) : HCComparedTrace s t p a xs := by
  induction reads with
  | done => exact .done
  | west dir _ ih => exact .west rfl dir ih
  | north dir _ ih => exact .north rfl dir ih

theorem hcBackPath_compared (s : Finset Cell) (t : HCGrid) (p : Cell)
    (fuel : ℕ) (a : Cell) (xs : List Cell) (h : hcBackPath s t p fuel a = some xs) :
    HCComparedTrace s t p a xs := (hcBackPath_reads s t p fuel a xs h).compared

theorem HCComparedTrace.west_dir {s : Finset Cell} {t : HCGrid} {p a : Cell}
    {xs : List Cell} {i j : ℕ} (tr : HCComparedTrace s t p a xs) (edge : HCWestIn i j xs) :
    hcBackDir s t p (i,j+1) = .right := tr.reads.at_west edge

/-- The ceiling at column j is one above the horizontal edge connecting j
to j+1. After the old endpoint column the bound is vacuous. -/
def hcPathCeiling (s : Finset Cell) (p a : Cell) (xs : List Cell) (j : ℕ) : ℕ :=
  hcColumnFloor p xs (j+1) - 2 + if a.2 ≤ j then s.sup Prod.fst + 1 else 0

theorem hcPathCeiling_mono (s : Finset Cell) (p a : Cell) (xs : List Cell) :
    Monotone (hcPathCeiling s p a xs) := by
  intro j k hj
  have mono : hcColumnFloor p xs (j+1) ≤ hcColumnFloor p xs (k+1) :=
    hcColumnFloor_mono p xs (Nat.succ_le_succ hj)
  unfold hcPathCeiling
  by_cases first : a.2 ≤ j <;> by_cases second : a.2 ≤ k <;>
    simp only [first,second,if_true,if_false] <;> omega

/-- For two consecutive pivots in the same column, every possible crossing
with a horizontal edge of an older backward path encounters its strict
comparison. No information about the new distinguished value is required. -/
theorem hcCeiling_of_backward (shape : YoungDiagram) (t : HCGrid) (p a : Cell)
    (xs : List Cell) (tr : HCComparedTrace shape.cells t p a xs)
    (hs : ∀ z ∈ xs, z ∈ shape.cells) (positiveRow : 0 < p.1) :
    HCCeiling shape.cells t p.2 (hcPathCeiling shape.cells p a xs) := by
  refine ⟨hcPathCeiling_mono _ _ _ _, ?_⟩
  intro c hc minCol wall downMem
  have cuts := hcColumnFloor_cuts tr.trace
  by_cases beyond : a.2 ≤ c.2
  · have top : c.1 ≤ shape.cells.sup Prod.fst := Finset.le_sup hc
    simp only [hcPathCeiling,if_pos beyond] at wall
    omega
  · have within : c.2+1 ≤ a.2 := by omega
    obtain ⟨r,west,cut⟩ := cuts.2.2 (c.2+1) (by omega) within
    simp only [Nat.add_sub_cancel] at west
    have baseFloor := cuts.1 p.2 (by rfl)
    have increase := hcColumnFloor_mono p xs (show p.2 ≤ c.2+1 by omega)
    have rpos : 0 < r := by omega
    have row : c.1+1 = r := by
      simp only [hcPathCeiling,if_neg beyond,Nat.add_zero,cut] at wall
      omega
    have highMem := hs _ west.high_mem
    have upperMem : hcRight c ∈ shape.cells := shape.up_left_mem
      (show c.1 ≤ r by omega) (le_refl _) highMem
    refine ⟨upperMem,?_⟩
    have choice := tr.west_dir west
    have anchor : p.2 < c.2+1 := by omega
    have downEq : (r,c.2) = hcDown c := Prod.ext row.symm rfl
    have upperEq : (r-1,c.2+1) = hcRight c := Prod.ext (show r-1 = c.1 by omega) rfl
    have chosen : hcBackwardChoice (some (t (hcDown c))) (some (t (hcRight c))) = .right := by
      simpa [hcBackDir,anchor,rpos,hcRead,downEq,upperEq,downMem,upperMem] using choice
    exact hcWall_from_backward_left _ _ chosen

end TableauFleet

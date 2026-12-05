import HookContentForwardBarrier
import ReverseColumnFloor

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

theorem hcBackPath_compared (s : Finset Cell) (t : HCGrid) (p : Cell)
    (fuel : ℕ) (a : Cell) (xs : List Cell) (h : hcBackPath s t p fuel a = some xs) :
    HCComparedTrace s t p a xs := by
  induction fuel generalizing a xs with
  | zero =>
    by_cases hit : a = p
    · subst a
      have eq : [p] = xs := by simpa [hcBackPath] using h
      exact eq ▸ .done
    · simp [hcBackPath,hit] at h
  | succ n ih =>
    by_cases hit : a = p
    · subst a
      have eq : [p] = xs := by simpa [hcBackPath] using h
      exact eq ▸ .done
    by_cases bad : a.1 < p.1 ∨ a.2 < p.2
    · simp [hcBackPath,hit,bad] at h
    cases dir : hcBackDir s t p a with
    | stop =>
      unfold hcBackDir at dir
      simp only [hcBackPath,if_neg hit,if_neg bad,dir] at h
      contradiction
    | right =>
      let b : Cell := (a.1,a.2-1)
      have col := hcBackDir_left dir
      have edge : a = hcRight b := Prod.ext rfl (by change a.2 = a.2-1+1; omega)
      have eq : (hcBackPath s t p n b).map (a :: ·) = some xs := by
        unfold hcBackDir at dir
        simpa only [hcBackPath,if_neg hit,if_neg bad,dir] using h
      cases rec : hcBackPath s t p n b with
      | none => simp [rec] at eq
      | some rest =>
        have same : a :: rest = xs := by simpa [rec] using eq
        exact same ▸ .west edge dir (ih _ _ rec)
    | down =>
      let b : Cell := (a.1-1,a.2)
      have row := hcBackDir_up dir
      have edge : a = hcDown b := Prod.ext (by change a.1 = a.1-1+1; omega) rfl
      have eq : (hcBackPath s t p n b).map (a :: ·) = some xs := by
        unfold hcBackDir at dir
        simpa only [hcBackPath,if_neg hit,if_neg bad,dir] using h
      cases rec : hcBackPath s t p n b with
      | none => simp [rec] at eq
      | some rest =>
        have same : a :: rest = xs := by simpa [rec] using eq
        exact same ▸ .north edge dir (ih _ _ rec)

/-- A marked horizontal edge in such a path records a genuine west decision. -/
theorem HCComparedTrace.west_dir {s : Finset Cell} {t : HCGrid} {p a : Cell}
    {xs : List Cell} {i j : ℕ} (tr : HCComparedTrace s t p a xs) (edge : HCWestIn i j xs) :
    hcBackDir s t p (i,j+1) = .right := by
  induction edge generalizing a with
  | here rest =>
    cases tr with
    | west sh dir tail => exact dir
    | north sh dir tail =>
      obtain ⟨rest',eq⟩ := tail.trace.head
      have b := (List.cons.inj eq).1
      have rows := congrArg Prod.fst sh
      have same := congrArg Prod.fst b
      change i = _ + 1 at rows
      change i = _ at same
      omega
  | later xs c edge ih =>
    cases tr with
    | done => cases edge
    | west _ _ tail => exact ih tail
    | north _ _ tail => exact ih tail

/-- The ceiling at column j is one above the horizontal edge connecting j
to j+1. After the old endpoint column the bound is vacuous. -/
def hcPathCeiling (s : Finset Cell) (p a : Cell) (xs : List Cell) (j : ℕ) : ℕ :=
  hcColumnFloor p xs (j+1) - 2 + if a.2 ≤ j then s.sup Prod.fst + 1 else 0

theorem hcPathCeiling_mono (s : Finset Cell) (p a : Cell) (xs : List Cell) :
    Monotone (hcPathCeiling s p a xs) := by
  intro j k hj
  have mono := hcColumnFloor_mono p xs (Nat.succ_le_succ hj)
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
    have upperEq : (r-1,c.2+1) = hcRight c := Prod.ext (by omega) rfl
    have chosen : hcBackwardChoice (some (t (hcDown c))) (some (t (hcRight c))) = .right := by
      simpa [hcBackDir,anchor,rpos,hcRead,downEq,upperEq,downMem,upperMem] using choice
    exact hcWall_from_backward_left _ _ chosen

end TableauFleet

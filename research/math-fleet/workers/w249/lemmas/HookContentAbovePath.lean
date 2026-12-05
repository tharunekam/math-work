import HookContentOldPathBarrier

/-! # Separation from every horizontal edge of the preceding candidate path -/

namespace TableauFleet

/-- Each particular horizontal edge computes the relevant column floor. -/
theorem hcColumnFloor_atWest {p a : Cell} {xs : List Cell} {i j : ℕ}
    (tr : HCBackTrace p a xs) (west : HCWestIn i j xs) :
    hcColumnFloor p xs (j+1) = i+1 := by
  induction west generalizing p a with
  | here rest =>
    cases tr with
    | @step _ b _ _ tail =>
      obtain ⟨r,head⟩ := tail.head
      have eq : b = (i,j) := (List.cons.inj head).1.symm
      subst b
      have cut := (hcColumnFloor_cuts tail).2.1 (j+1) (by omega)
      simpa only [hcColumnFloor,lt_self_iff_false,false_and,if_false,Nat.add_zero] using cut
  | later xs c edge ih =>
    cases tr with
    | done => cases edge
    | @step _ b _ _ tail =>
      have bcol := (tail.le_start (i,j+1) edge.high_mem).2
      have no : ¬ b.2 < j+1 := by omega
      obtain ⟨rs,hr⟩ := tail.head
      subst xs
      have value := ih tail
      simpa only [hcColumnFloor,no,and_false,if_false,Nat.add_zero] using value

/-- Start immediately above the pivot of an older candidate's backward
path. Every prefix of the next forward insertion stays strictly above
each horizontal step of that older path in the same column. -/
theorem hcForward_strictly_above_old_west (shape : YoungDiagram) (t : HCGrid) (p a : Cell)
    (xs : List Cell) (compared : HCComparedTrace shape.cells t p a xs)
    (support : ∀ z ∈ xs, z ∈ shape.cells) (positive : 0 < p.1)
    (pivot : Cell) (row : pivot.1 + 1 = p.1) (col : pivot.2 = p.2)
    (hp : pivot ∈ shape.cells) (fuel : ℕ) (i j : ℕ)
    (edge : HCWestIn i j xs) (atCol : (hcForwardWalk shape.cells fuel t pivot).2.2 = j) :
    (hcForwardWalk shape.cells fuel t pivot).2.1 < i := by
  have tr := compared.trace
  have wall := hcCeiling_of_backward shape t p a xs compared support positive
  have floorStart := (hcColumnFloor_cuts tr).1 p.2 (by rfl)
  have step := hcColumnFloor_mono p xs (show p.2 ≤ pivot.2+1 by omega)
  have start : pivot.1 ≤ hcPathCeiling shape.cells p a xs pivot.2 := by
    unfold hcPathCeiling
    split <;> omega
  have bound := hcForwardWalk_under_ceiling shape.cells t p.2
    (hcPathCeiling shape.cells p a xs) wall fuel t pivot hp (by omega) start (fun _ _ => rfl)
  change (hcForwardWalk shape.cells fuel t pivot).2.1 ≤
    hcPathCeiling shape.cells p a xs (hcForwardWalk shape.cells fuel t pivot).2.2 at bound
  have aj := (tr.le_start (i,j+1) edge.high_mem).2
  have nonterminal : ¬ a.2 ≤ j := by omega
  have floorJ := hcColumnFloor_atWest tr edge
  have baseRow := (hcColumnFloor_cuts tr).1 p.2 (by rfl)
  have pivotCol := tr.pivot_le.2
  have hcol : p.2 ≤ j := by
    have xy := tr.pivot_le
    -- Every west edge ends weakly to the right of the path's pivot.
    have go {q : Cell} {ps : List Cell} (ht : HCBackTrace p q ps)
        (w : HCWestIn i j ps) : p.2 ≤ j := by
      induction w generalizing q with
      | here rest =>
        cases ht with
        | @step _ b _ _ tail =>
          obtain ⟨rs,hr⟩ := tail.head
          have e : b = (i,j) := (List.cons.inj hr).1.symm
          exact e ▸ tail.pivot_le.2
      | later _ _ w ih =>
        cases ht with
        | done => cases w
        | step _ tail => exact ih tail
    exact go tr edge
  have higher := hcColumnFloor_mono p xs (show p.2 ≤ j+1 by omega)
  rw [atCol] at bound
  simp only [hcPathCeiling,if_neg nonterminal,Nat.add_zero,floorJ] at bound
  omega

end TableauFleet

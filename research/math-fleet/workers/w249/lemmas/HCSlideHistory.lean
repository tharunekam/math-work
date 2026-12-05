import ReverseColumnFloor
import HookContentForwardOrder

namespace TableauFleet

/-- A reverse direction only inspects grid entries strictly northwest in
diagonal rank, an invariant under all later southeast forward moves. -/
theorem hcBackDir_lower_congr (s : Finset Cell) (pivot c : Cell) (f g : HCGrid)
    (agree : ∀ z, hcRank z < hcRank c → f z = g z) :
    hcBackDir s f pivot c = hcBackDir s g pivot c := by
  have read {z : Cell} (hr : hcRank z < hcRank c) : hcRead s f z = hcRead s g z := by
    simp only [hcRead, agree z hr]
  by_cases hcol : pivot.2 < c.2 <;> by_cases hrow : 0 < c.1
  all_goals simp only [hcBackDir, hcol, hrow, ↓reduceIte]
  all_goals try rw [read (z := (c.1,c.2-1)) (by simp only [hcRank]; omega)]
  all_goals try rw [read (z := (c.1-1,c.2)) (by simp only [hcRank]; omega)]

def hcStepSign (a b : Cell) : ℤ := if a.1 = b.1 then 1 else -1

theorem hcUndoEdge_apply {a b : Cell} (hne : a ≠ b) (t : HCGrid) :
    hcUndoEdge b a (hcSlideEdge a b hne (hcStepSign a b) t) = t :=
  (hcSlideEdge a b hne (hcStepSign a b)).symm_apply_apply t

/-- The recorded prefix can be read backwards in any future grid whose
lower diagonals agree. Its actual reverse exchanges restore the original grid. -/
structure HCSlideHistory (s : Finset Cell) (p : Cell) (initial current : HCGrid)
    (a : Cell) (path : List Cell) : Prop where
  trace : HCBackTrace p a path
  undo : hcUndoPath path current = initial
  readback : ∀ (g : HCGrid), (∀ z, hcRank z < hcRank a → g z = current z) →
    ∀ n, hcRank a ≤ n → hcBackPath s g p n a = some path

theorem hcSlideHistory_start (s : Finset Cell) (p : Cell) (t : HCGrid) :
    HCSlideHistory s p t t p [p] where
  trace := .done
  undo := rfl
  readback g _ n _ := by cases n <;> simp [hcBackPath]

theorem hcSlideHistory_step {s : Finset Cell} {p a b : Cell} {initial t : HCGrid}
    {xs : List Cell} (prev : HCSlideHistory s p initial t a xs) (edge : hcEdge a b)
    (back : hcBackDir s (hcSlideEdge a b (hcEdge_ne edge) (hcStepSign a b) t) p b =
      if b.1 = a.1 then .right else .down) :
    HCSlideHistory s p initial (hcSlideEdge a b (hcEdge_ne edge) (hcStepSign a b) t) b (b :: xs) := by
  let next := hcSlideEdge a b (hcEdge_ne edge) (hcStepSign a b) t
  have rank : hcRank b = hcRank a + 1 := by
    rcases edge with rfl | rfl <;> simp [hcRank, hcRight, hcDown] <;> omega
  refine ⟨.step edge prev.trace, ?_, ?_⟩
  · rw [hcUndoPath_peel prev.trace, hcUndoEdge_apply]
    exact prev.undo
  · intro g agree n room
    have dir := (hcBackDir_lower_congr s p b g next agree).trans back
    have past : ∀ z, hcRank z < hcRank a → g z = t z := by
      intro z hz
      have za : z ≠ a := fun he => by subst z; omega
      have zb : z ≠ b := fun he => by subst z; omega
      rw [agree z (by omega)]
      simp [hcSlideEdge,za,zb]
    have bounds := prev.trace.pivot_le
    cases n with
    | zero => omega
    | succ n =>
      have tail := prev.readback g past n (by omega)
      rcases edge with rfl | rfl
      · have hit : hcRight a ≠ p := fun he => by
          have := congrArg Prod.snd he
          change a.2+1 = p.2 at this
          omega
        have good : ¬ ((hcRight a).1 < p.1 ∨ (hcRight a).2 < p.2) := by
          simp only [hcRight]; omega
        have d : hcBackDir s g p (hcRight a) = .right := by simpa [hcRight] using dir
        unfold hcBackDir at d
        simp only [hcBackPath, if_neg hit, if_neg good, d]
        simpa [hcRight, tail]
      · have hit : hcDown a ≠ p := fun he => by
          have := congrArg Prod.fst he
          change a.1+1 = p.1 at this
          omega
        have good : ¬ ((hcDown a).1 < p.1 ∨ (hcDown a).2 < p.2) := by
          simp only [hcDown]; omega
        have d : hcBackDir s g p (hcDown a) = .down := by simpa [hcDown] using dir
        unfold hcBackDir at d
        simp only [hcBackPath, if_neg hit, if_neg good, d]
        simpa [hcDown, tail]

end TableauFleet

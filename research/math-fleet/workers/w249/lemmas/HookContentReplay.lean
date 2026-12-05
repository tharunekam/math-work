import HookContentCandidates
import ReverseTrace

/-! # Replay one complete HC insertion, including the full hook grid -/

namespace TableauFleet

theorem hcInsert_unrecord (s : Finset Cell) (t h : HCGrid) (p : Cell)
    (hp : p ∈ s) (zero : h p = 0) :
    let last := (hcForwardWalk s (hcFuel s) t p).2
    let newHook := (hcInsert s (t,h) p).2
    (fun c : Cell => if c.2 = p.2 then
      hcUnrecord p.1 last.1 (fun r => newHook (r,p.2)) c.1 else newHook c) = h := by
  let last := (hcForwardWalk s (hcFuel s) t p).2
  have row : p.1 ≤ last.1 := (hcWalk_preserves s (hcFuel s) t p hp).2.1
  let oldCol := fun r => h (r,p.2)
  let newCol := hcRecord p.1 last.1 ((last.2 : ℤ)-p.2) oldCol
  have value : (fun r => (hcInsert s (t,h) p).2 (r,p.2)) = newCol := by
    funext r
    change (if p.2 = p.2 then newCol r else h (r,p.2)) = newCol r
    simp
  have recovered : hcUnrecord p.1 last.1 newCol = oldCol :=
    hcUnrecord_record _ _ row _ _ zero
  funext c
  by_cases same : c.2 = p.2
  · change (if c.2 = p.2 then hcUnrecord p.1 last.1
       (fun r => (hcInsert s (t,h) p).2 (r,p.2)) c.1 else (hcInsert s (t,h) p).2 c) = h c
    rw [if_pos same,value,recovered]
    change h (c.1,p.2) = h c
    exact congrArg h (Prod.ext rfl same.symm)
  · rw [if_neg same]
    change (if c.2 = p.2 then _ else h c) = h c
    rw [if_neg same]

/-- Once the chosen path is identified with the genuine forward path, the
entire inverse step recovers the original two grids. This includes every
entry in other columns and all rows outside the recorded segment. -/
theorem hcExtract_after_insert (s : Finset Cell) (t h : HCGrid) (p : Cell)
    (hp : p ∈ s) (zero : h p = 0) (path : List Cell)
    (trace : HCBackTrace p (hcForwardWalk s (hcFuel s) t p).2 path)
    (pick : hcPickPath s (hcInsert s (t,h) p).1 (hcInsert s (t,h) p).2 p = some path)
    (undo : hcUndoPath path (hcInsert s (t,h) p).1 = t) :
    hcExtract s (hcInsert s (t,h) p) p = some (t,h) := by
  have head : path.head? = some (hcForwardWalk s (hcFuel s) t p).2 := by
    obtain ⟨tail,eq⟩ := trace.head
    simp [eq]
  have bindSome {α β : Type} (v : α) (f : α → Option β) : (some v >>= f) = f v := rfl
  simp only [hcExtract, pick, bindSome, head, undo, hcInsert_unrecord s t h p hp zero]
  rfl

end TableauFleet

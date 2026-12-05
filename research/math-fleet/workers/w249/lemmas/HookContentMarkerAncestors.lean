import HookContentCandidates
import HookContentPathKeys
import HookContentBounds

/-! # Recovering the exact old hook and its checked path in the two nonterminal rows -/

namespace TableauFleet

def HCAllCandidates (s : Finset Cell) (t h : HCGrid) (p : Cell) : Prop :=
  ∀ c, hcEnrolled s h p c → ∃ q, hcCandidatePath s t h p c q

/-- The next insertion either starts a fresh column at its bottom, or has
the complete successful family of candidates for the preceding row. -/
def HCOldCandidates (shape : YoungDiagram) (t h : HCGrid) (p : Cell) : Prop :=
  (∀ c ∈ shape.cells, c.2 = p.2 → c.1 ≤ p.1) ∨
    HCAllCandidates shape.cells t h (hcDown p)

theorem hcRecorded_at (s : Finset Cell) (t h : HCGrid) (p c : Cell) (col : c.2 = p.2) :
    (hcInsert s (t,h) p).2 c =
      hcRecord p.1 (hcForwardWalk s (hcFuel s) t p).2.1
        (((hcForwardWalk s (hcFuel s) t p).2.2 : ℤ)-p.2) (fun r => h (r,p.2)) c.1 := by
  cases walk : hcForwardWalk s (hcFuel s) t p with
  | mk table endpoint => simp [hcInsert, walk, col]

theorem hcNew_endpoint_candidate (μ : YoungDiagram) (t h : HCGrid) (p : Cell)
    (hp : p ∈ μ.cells) (path : List Cell)
    (raw : hcBackPath μ.cells (hcInsert μ.cells (t,h) p).1 p (μ.cells.card+1)
      (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2 = some path) :
    let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
    hcCandidatePath μ.cells (hcInsert μ.cells (t,h) p).1 (hcInsert μ.cells (t,h) p).2
      p (e.1,p.2) path := by
  let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
  let v := (hcInsert μ.cells (t,h) p).2
  obtain ⟨mem,row,mark,origin⟩ := hcInsert_marks_endpoint μ t h p hp
  have eq : hcHookStart v p (e.1,p.2) = e := origin
  refine ⟨⟨hcColumnOrder_mem.mpr mem,rfl,row,mark⟩,?_,?_⟩
  · rw [eq]
    exact (hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp).1
  · change hcBackPath μ.cells (hcInsert μ.cells (t,h) p).1 p (μ.cells.card+1)
        (hcHookStart v p (e.1,p.2)) = some path
    rw [eq]
    exact raw

/-- A mark strictly above the new endpoint is the northwest shift of a
strictly negative old mark. Its exact old path is recovered from the
previous insertion's successful family. -/
theorem hcUpper_oldCandidate (μ : YoungDiagram) (t h : HCGrid) (p c : Cell)
    (hp : p ∈ μ.cells) (prev : HCOldCandidates μ t h p)
    (enroll : hcEnrolled μ.cells (hcInsert μ.cells (t,h) p).2 p c)
    (above : c.1 < (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2.1) :
    let v := (hcInsert μ.cells (t,h) p).2
    let a := hcHookStart v p c
    let d : Cell := (c.1+1,p.2)
    ∃ xs, hcCandidatePath μ.cells t h (hcDown p) d xs ∧
      hcHookStart h (hcDown p) d = hcDown (hcRight a) ∧
      p.2 < (hcHookStart h (hcDown p) d).2 := by
  let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
  let v := (hcInsert μ.cells (t,h) p).2
  let a := hcHookStart v p c
  let d : Cell := (c.1+1,p.2)
  change c.1 < e.1 at above
  have he := hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp
  have dm : d ∈ μ.cells := μ.up_left_mem (by change c.1+1 ≤ e.1; omega) he.2.2.1 he.1
  obtain ⟨cm,cc,cr,neg⟩ := enroll
  have recorded := hcRecorded_at μ.cells t h p c cc
  change v c = hcRecord p.1 e.1 ((e.2 : ℤ)-p.2) (fun r => h (r,p.2)) c.1 at recorded
  change v c ≤ 0 at neg
  rw [recorded] at neg
  obtain ⟨hneg,shift⟩ := hcCandidate_shift p.1 e.1 p.2 c.1 ((e.2 : ℤ)-p.2)
    (fun r => h (r,p.2)) cr above neg
  change h (c.1+1,p.2) < 0 at hneg
  have ed : hcEnrolled μ.cells h (hcDown p) d :=
    ⟨hcColumnOrder_mem.mpr dm,rfl,by change p.1+1≤c.1+1; omega,le_of_lt hneg⟩
  rcases prev with bot | all
  · have ub := bot d dm rfl
    change c.1+1 ≤ p.1 at ub
    omega
  · obtain ⟨xs,hxs⟩ := all d ed
    have eq : hcHookStart h (hcDown p) d = hcDown (hcRight a) := by
      change hcCandidateCell p.2 (c.1+1) (h (c.1+1,p.2)) =
        hcDown (hcRight (hcCandidateCell p.2 c.1 (v c)))
      rw [recorded]
      exact shift.symm
    refine ⟨xs,hxs,eq,?_⟩
    change p.2 < p.2 + (-(h (c.1+1,p.2))).toNat
    omega

/-- Below the endpoint both the hook cell and the decoded origin are unchanged. -/
theorem hcLower_oldCandidate (μ : YoungDiagram) (t h : HCGrid) (p c : Cell)
    (hp : p ∈ μ.cells) (prev : HCOldCandidates μ t h p)
    (enroll : hcEnrolled μ.cells (hcInsert μ.cells (t,h) p).2 p c)
    (below : (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2.1 < c.1) :
    let v := (hcInsert μ.cells (t,h) p).2
    ∃ xs, hcCandidatePath μ.cells t h (hcDown p) c xs ∧
      hcHookStart h (hcDown p) c = hcHookStart v p c := by
  let e := (hcForwardWalk μ.cells (hcFuel μ.cells) t p).2
  let v := (hcInsert μ.cells (t,h) p).2
  obtain ⟨cm,cc,cr,neg⟩ := enroll
  have hm := hcColumnOrder_mem.mp cm
  have he := (hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp).2.1
  have orig : (c.1,p.2) = c := Prod.ext rfl cc.symm
  have value : v c = h c := by
    rw [show v c = _ from hcRecorded_at μ.cells t h p c cc]
    exact (hcCandidate_below p.1 e.1 p.2 c.1 ((e.2 : ℤ)-p.2)
      (fun r => h (r,p.2)) below).1.trans (congrArg h orig)
  rcases prev with bot | all
  · have ub := bot c hm cc
    omega
  · have ed : hcEnrolled μ.cells h (hcDown p) c :=
      ⟨cm,cc,by change p.1+1≤c.1; omega,by simpa only [← value] using neg⟩
    obtain ⟨xs,hxs⟩ := all c ed
    refine ⟨xs,hxs,?_⟩
    change (c.1,p.2+(-(h c)).toNat) = (c.1,p.2+(-(v c)).toNat)
    rw [value]

end TableauFleet

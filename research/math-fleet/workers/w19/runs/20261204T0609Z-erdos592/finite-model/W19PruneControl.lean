/- SPDX-License-Identifier: Apache-2.0
Consequences of actual arbitrary-height pruning for empty proper subtrees,
the root's explicit zero quota, and the final unmarked physical cell.
-/
import W19PhysicalPrune
import W19PhysicalTrace
namespace W19PruneControl
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19MarkedCuts W19PhysicalLeafMask
  W19ControlShape W19PhysicalTrace W19PhysicalPrune

private theorem cutCount {k : ℕ → Bool} {u v} (h : LeafMask k u v) (p : Option ℕ) :
    (cutValuesFrom p u).length = u.count .cut := by
  induction h generalizing p with
  | nil => rfl
  | dropBuilder x _ ih | dropArchitect x _ ih => exact ih p
  | builder x _ ih => simpa [cutValuesFrom] using ih (some x)
  | architect le _ ih => simpa [cutValuesFrom] using ih none
  | leaf x _ ih =>
    cases k x <;> simp [cutValuesFrom,ih]

/-- A proper subtree is read in marked mode exactly when at least one
of the requested original cut values belongs to that subtree. -/
theorem subMode (k : ℕ → Bool) (d : ℕ) (b : Bool) {s : List Event} {x : Value d}
    (read : Reads (sub d b) s x) (clock : (0 :: s.filterMap Event.number).Pairwise (·<·)) :
    ∃ b' t, Reads (sub d b') t x ∧ LeafMask k t s ∧
      (b'=true ↔ (cutValuesFrom none s).filter k ≠ []) := by
  obtain ⟨b',t,_,r,h⟩ := subPrune k d b read
  have c := clock.sublist (h.numbers.cons_cons 0)
  have size : ((cutValuesFrom none s).filter k).length = t.count .cut :=
    (congrArg List.length (h.cutValues none none).symm).trans (cutCount h none)
  refine ⟨b',t,r,h,?_⟩
  cases b' with
  | false =>
    have empty := List.length_eq_zero_iff.mp (size.trans (subFalseNoCuts _ r))
    simp [empty]
  | true =>
    have pos := subTrueMandatory d r c
    constructor
    · intro _ empty
      simp [empty] at size
      omega
    · intro _
      rfl

/-- When the selector removes all cuts, the root remains an Architect
decision with quota zero; its original physical vertex is retained. -/
theorem rootEmpty (k : ℕ → Bool) (d : ℕ) {s : List Event} {x : Value (d+1)}
    (read : Reads (root d) s x) (clock : (0 :: s.filterMap Event.number).Pairwise (·<·))
    (empty : (cutValuesFrom none s).filter k = []) :
    ∃ t, Reads (node 0 (sub d)) t x ∧ LeafMask k (.architect 0 :: t) s := by
  obtain ⟨t,r,h,kept,c⟩ := rootPruneExact k d 0 read clock
  have size : t.count .cut = 0 := by rw [← cutCount h none,kept,empty]; rfl
  cases r with
  | @architect _ q u _ rr =>
    cases q with
    | zero => exact ⟨u,rr,h⟩
    | succ n =>
      have pos := positiveNodeHit (sub d) (subTrueMandatory d) n rr c
      simp at size
      omega

/-- The pruned physical preorder spells precisely the original physical
tuple/word and ends in an ordinary (unmarked) cell at every positive height. -/
theorem prunedSentinel (k : ℕ → Bool) (d : ℕ) {s : List Event} {x : Value (d+1)}
    (read : Reads (root d) s x) (clock : (0 :: s.filterMap Event.number).Pairwise (·<·)) :
    ∃ t ts, Reads (root d) t x ∧ LeafMask k t s ∧
      ts.flatMap Token.trace=t ∧ ts.filterMap Token.physical=transcript (d+1) x ∧
      EndsPlain ts := by
  obtain ⟨t,r,h,_,c⟩ := rootPruneExact k d 0 read clock
  obtain ⟨ts,a,b,z⟩ := rootPhysical d r c
  exact ⟨t,ts,r,h,a,b,z⟩
end W19PruneControl

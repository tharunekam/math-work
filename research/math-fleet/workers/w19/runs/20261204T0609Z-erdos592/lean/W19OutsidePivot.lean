/- SPDX-License-Identifier: Apache-2.0
The middle owner of an outside play. Its first view is the right endpoint
of the first pair, and its second view is the left endpoint of the next
pair. Physical heights, pending siblings and both opponents are arbitrary.
-/
import W19LateCursorStack

namespace W19OutsidePivot
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19MarkedCuts W19FinishTransfer W19CausalCursor W19LateCursorStack

/-- The shared child is the final mark in the first projection and the
initial mark in the second projection. Both counts are chosen at the node. -/
def plan (n m : ℕ) : List HeaderReader :=
  List.replicate n .first ++ .both :: List.replicate m .second

theorem counts (n m : ℕ) :
    headerCount false (plan n m) = n+1 ∧ headerCount true (plan n m) = m+1 := by
  simp [headerCount,plan,HeaderReader.reads]

/-- Every remaining marked sibling is invisible on the specified side. -/
def Silent {H d : ℕ} (k : Stack H d) (side : Bool) : Prop :=
  ∀ rs ∈ pending k, ∀ r ∈ rs, r.reads side = false

private theorem plainBind {A B : Type} (p : Script A) (k : A → Script B)
    (hp : Plain p) (hk : ∀ x, Plain (k x)) : Plain (p.bind k) := by
  induction p with
  | done x => exact hk x
  | builder t ih => exact fun i => ih i (hp i)
  | architect | cut => exact hp.elim

private theorem plainCopies {A : Type} (p : Script A) (hp : Plain p) (n i : ℕ) :
    Plain (children (fun _ => p) n i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact plainBind _ _ hp fun _ => plainBind _ _ (ih (i+1)) fun _ => trivial

theorem plain_of_silent {H d : ℕ} (k : Stack H d) (side : Bool) (h : Silent k side) :
    ∀ x, Plain (render k side x) := by
  induction k with
  | root => exact fun _ => trivial
  | @frame d rs c up ih =>
    have htail : Silent up side := fun rs' hm => h rs' (List.mem_cons_of_mem _ hm)
    have hs : headerIndices side c.marks = [] := by
      have emp : c.marks.filter (fun p => p.1.reads side) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp
        have mem : p.1 ∈ rs := c.roles ▸ List.mem_map_of_mem (f := Prod.fst) hp
        simp [h rs List.mem_cons_self _ mem]
      simp [headerIndices,emp]
    intro x
    simp only [render,NodeCursor.run,childRun,hs,List.not_mem_nil,decide_false]
    exact plainBind _ _ (plainCopies _ (subFalsePlain d) _ _) fun _ => ih htail _

/-- Open the positive middle node using the two actual winning Architect
choices. The common physical arity and index allocation are made only
after those current choices have been obtained. -/
theorem openLive {X Z : Type} {H d : ℕ} (up : Stack H (d+1)) (f : ℕ → ℕ)
    (hf : StrictMono f) (P : Option (X × Value H × Bool) → Prop)
    (Q : Option (Value H × Z × Bool) → Prop) (hp : ¬P none) (hq : ¬Q none)
    (x : Script X) (z : Script Z) (a b floor : ℕ)
    (hl : PairTurn f P false x ((sub (d+1) true).bind (render up false)) a)
    (hr : PairTurn f Q true ((sub (d+1) true).bind (render up true)) z b) :
    ∃ (n m : ℕ) (c : NodeCursor (Value d) (Value (d+1)) (plan n m)) (t : ℕ),
      floor<t ∧ PairTurn f P false x (c.run false (sub d) (render up false)) t ∧
      PairTurn f Q true (c.run true (sub d) (render up true)) z t := by
  obtain ⟨n,hn⟩ := hl
  obtain ⟨m,hm⟩ := hr
  refine ⟨n,m,?_⟩
  apply openHeader up _ f hf (PairTurn f P false x) (fun p => PairTurn f Q true p z)
    (rightTurnBuilder _ _ hp _) (leftTurnBuilder _ _ hq _) a b floor
  · rw [(counts n m).1]
    exact hn
  · rw [(counts n m).2]
    exact hm

/-- Execute the common middle leaf at any height. Both live pairs change
turn at the same fresh numerical value. Afterward the middle owner's first
continuation is plain and its two physical continuations transfer. -/
theorem jointCut {X Z : Type} {H : ℕ} (k : Stack H 0) (quiet : Silent k false)
    (f : ℕ → ℕ) (hf : StrictMono f) (P : Option (X × Value H × Bool) → Prop)
    (Q : Option (Value H × Z × Bool) → Prop) (hp : ¬P none) (hq : ¬Q none)
    (x : Script X) (z : Script Z) (a b floor : ℕ)
    (hl : PairTurn f P false x ((leaf true).bind (render k false)) a)
    (hr : PairTurn f Q true ((leaf true).bind (render k true)) z b) :
    ∃ t, floor<t ∧ Plain (render k false t) ∧
      Transfers f (render k false t) (render k true t) ∧
      PairTurn f P true x (render k false t) t ∧
      PairTurn f Q false (render k true t) z t := by
  obtain ⟨t,hi,hl',hr'⟩ := leafStep k .both f hf (PairTurn f P false x)
    (fun p => PairTurn f Q true p z) (rightTurnBuilder _ _ hp _) (leftTurnBuilder _ _ hq _)
    a b floor hl hr
  exact ⟨t,hi,plain_of_silent k false quiet t,transfer k f false true t,hl',hr'⟩

end W19OutsidePivot

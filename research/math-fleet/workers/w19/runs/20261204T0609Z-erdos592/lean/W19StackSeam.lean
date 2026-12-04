/- SPDX-License-Identifier: Apache-2.0
A concrete rank-three post-cut stack whose only remaining marks are in
the current leaf row gives the exact original-cursor input to tail replay.
Every unmarked ancestor child stays present and receives actual values.
-/
import W19LateCursorStack
import W19LiveCursorTail
namespace W19StackSeam
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19MarkedCuts
  W19CausalCursor W19LateCursorStack W19HeaderReadback W19LiveCursorTail

private theorem plainBind {A B} (p : Script A) (k : A → Script B)
    (hp : Plain p) (hk : ∀ a, Plain (k a)) : Plain (p.bind k) := by
  induction p with
  | done x => exact hk x
  | builder t ih => exact fun i => ih i (hp i)
  | architect | cut => exact hp.elim

private theorem plainChildren {A} (p : Script A) (hp : Plain p) (n s : ℕ) :
    Plain (children (fun _ => p) n s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    exact plainBind _ _ hp (fun _ => plainBind _ _ (ih (s+1)) (fun _ => trivial))

/-- If all remaining ancestor plans are empty, the two original
continuations are literally the same plain script, not just equivalent
games or equal marked subsequences. -/
theorem exhausted {H d : ℕ} (k : Stack H d) (hem : ∀ rs∈pending k,rs=[]) :
    ∀ x, render k false x=render k true x ∧ Plain (render k false x) := by
  induction k with
  | root => exact fun _ => ⟨rfl,trivial⟩
  | @frame d rs c up ih =>
    have he : rs=[] := hem rs List.mem_cons_self
    have empty : c.marks=[] := by simpa using c.roles.trans he
    have hup := ih (fun r hr => hem r (List.mem_cons_of_mem _ hr))
    intro x
    simp only [render,NodeCursor.run,childRun,empty,headerIndices,List.filter_nil,List.map_nil,
      List.not_mem_nil,decide_false]
    constructor
    · exact congrArg (Script.bind _) (funext fun ys => (hup (c.put ys x)).1)
    · exact plainBind _ _ (plainChildren (sub d false) (subFalsePlain d) c.len c.start)
        (fun ys => (hup (c.put ys x)).2)

private theorem sortedMarks {A V : Type} {rs} (c : NodeCursor A V rs) :
    c.marks.Pairwise (fun p q => p.2<q.2) := by
  exact List.pairwise_map.mp (List.pairwise_append.mp c.ordered).1

private theorem boundedMarks {A V : Type} {rs} (c : NodeCursor A V rs) :
    ∀ p∈c.marks, c.start≤p.2 ∧ p.2<c.start+c.len := by
  intro p hp
  have hm : p.2∈c.marks.map Prod.snd := List.mem_map_of_mem hp
  exact ⟨c.lower _ hm,(List.pairwise_append.mp c.ordered).2.2 _ hm _ List.mem_cons_self⟩

/-- The physical-all-odd seam requires only the remaining reader list and
the emptiness of the outer plans. The Input preserves the true arity,
index list, physical tuple reconstruction, and all plain ancestor suffixes. -/
theorem rowInput {H : ℕ} {rs : List HeaderReader} (c : NodeCursor ℕ (ℕ → Value 1) rs)
    (up : Stack H 1) (x : ℕ) (em : ∀ s∈pending up,s=[]) :
    ∃ i : Input (Value H), i.retained.map Prod.fst=rs ∧
      script i false=render (.frame (d:=0) c up) false x ∧ script i true=render (.frame (d:=0) c up) true x := by
  let i : Input (Value H) := {
    count := c.len
    start := c.start
    past := []
    before := by simp
    retained := c.marks
    sorted := sortedMarks c
    bounds := boundedMarks c
    next := fun ys => render up false (c.put ys x)
    plain := fun ys => (exhausted up em (c.put ys x)).2 }
  refine ⟨i,c.roles,rfl,?_⟩
  change (children _ _ _).bind _=(children _ _ _).bind _
  apply congrArg (Script.bind _)
  funext ys
  exact (exhausted up em (c.put ys x)).1

end W19StackSeam

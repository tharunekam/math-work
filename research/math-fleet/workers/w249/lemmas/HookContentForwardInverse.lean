import HookContentStepPriority
import ReverseScanLayout

/-! # The reverse hook-content scan recovers each forward integer grid -/

namespace TableauFleet

theorem hcInsert_before_hook (s : Finset Cell) (st : HCGrid × HCGrid) (p c : Cell)
    (before : hcBefore c p) : (hcInsert s st p).2 c = st.2 c := by
  rcases st with ⟨t,h⟩
  change (if c.2 = p.2 then _ else h c) = h c
  by_cases eq : c.2 = p.2
  · have early : c.1 < p.1 := by unfold hcBefore at before; omega
    have impossible : ∀ r, ¬(p.1 ≤ c.1 ∧ c.1 ≤ r) := by intro r; omega
    rw [if_pos eq]
    simp only [hcRecord,impossible,if_false]
    exact congrArg h (Prod.ext rfl eq.symm)
  · exact if_neg eq

theorem hcForwardList_earlier_hook (s : Finset Cell) (t : HCGrid) (xs : List Cell) (c : Cell)
    (before : ∀ p ∈ xs, hcBefore c p) :
    (xs.foldr (fun x st => hcInsert s st x) (t,fun _ => 0)).2 c = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.foldr_cons,hcInsert_before_hook _ _ p c (before p List.mem_cons_self)]
    exact ih (fun a ha => before a (List.mem_cons_of_mem p ha))

private theorem hcSuffix_previous {μ : YoungDiagram} {p : Cell} {tail : List Cell}
    (h : HCSuffixLayout μ (p::tail)) (t hook : HCGrid)
    (prev : ∀ q, tail.head? = some q → HCAllCandidates μ.cells t hook q) :
    HCOldCandidates μ t hook p := by
  have later (c : Cell) (hm : c ∈ μ.cells) (col : c.2 = p.2) (row : p.1 < c.1) :
      c ∈ tail := by
    have full := h.complete p List.mem_cons_self c hm (Or.inr ⟨col.symm,row.le⟩)
    have ne : c ≠ p := by intro eq; rw [eq] at row; omega
    exact (List.mem_cons.mp full).resolve_left ne
  cases tail with
  | nil =>
    left
    intro c hm col
    by_contra! below
    have invalid := later c hm col below
    simp at invalid
  | cons q rest =>
    rcases h.successor with eq | next
    · right
      exact eq ▸ prev q rfl
    · left
      intro c hm col
      by_contra! below
      have lo := h.tail.col_le c (later c hm col below)
      omega

/-- Fold the insertions from right to left in column-major order and retain
the head's complete candidate family together with the exact inverse fold. -/
theorem hcForwardSuffix_replay (μ : YoungDiagram) (initial : HCGrid) (cells : List Cell)
    (layout : HCSuffixLayout μ cells) :
    let st := cells.foldr (fun p old => hcInsert μ.cells old p) (initial,fun _ => 0)
    HCOrdered {c | c ∈ cells} (hcNormal st.1) ∧
    (∀ p, cells.head? = some p → HCAllCandidates μ.cells st.1 st.2 p) ∧
    cells.foldlM (hcExtract μ.cells) st = some (initial,fun _ => 0) := by
  induction cells with
  | nil => simp [HCOrdered]
  | cons p tail ih =>
    let prev := tail.foldr (fun c old => hcInsert μ.cells old c) (initial,fun _ => 0)
    let active : Set Cell := {c | c ∈ p::tail}
    have hp : p ∈ active := List.mem_cons_self
    have R : HCActiveRegion μ.cells active := layout.region
    obtain ⟨sorted,known,back⟩ := ih layout.tail
    have earlier := (List.pairwise_cons.mp layout.sorted).1
    have ord : HCOrderedExcept active (hcNormal prev.1) p := by
      intro a ha b hb edge diff
      have atail : a ∈ tail := (List.mem_cons.mp ha).resolve_left diff
      have btail := layout.tail.region.next a atail b (R.subset b hb) edge
      exact sorted a atail b btail edge
    have pred : HCPredecessorBound active (hcNormal prev.1) p := by
      intro a ha edge
      rcases List.mem_cons.mp ha with rfl|ht
      · exact False.elim (hcEdge_ne edge rfl)
      · exact False.elim ((hcBefore_asymm (earlier a ht)) (hcEdge_before edge))
    have zero : prev.2 p = 0 := hcForwardList_earlier_hook μ.cells initial tail p earlier
    have old := hcSuffix_previous layout prev.1 prev.2 known
    obtain ⟨step,all⟩ := hcInsert_replay_and_candidates R prev.1 prev.2 p hp
      (layout.complete p hp) ord pred zero old
    have ordered := hcWalk_ordered R prev.1 p hp ord pred
    refine ⟨ordered,?_,?_⟩
    · intro q he
      have eq : p = q := Option.some.inj he
      exact eq ▸ all
    · have step' : hcExtract μ.cells (hcInsert μ.cells prev p) p = some prev := step
      change (do
        let st ← hcExtract μ.cells (hcInsert μ.cells prev p) p
        tail.foldlM (hcExtract μ.cells) st) = some (initial,fun _ => 0)
      rw [step']
      exact back

/-- HC* is a left inverse of HC on all integer grids, including padded
content tabloids and the empty shape. -/
theorem hcBackward_forward (μ : YoungDiagram) (t : HCGrid) :
    hcBackward μ.cells (hcForward μ.cells t).1 (hcForward μ.cells t).2 =
      some (t,fun _ => 0) := by
  have back := (hcForwardSuffix_replay μ t _ (hcColumnOrder_layout μ)).2.2
  simpa only [hcBackward,hcForward,List.foldl_reverse] using back

end TableauFleet

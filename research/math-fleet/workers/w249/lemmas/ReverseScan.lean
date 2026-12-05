import ReverseScanStep

namespace TableauFleet

private theorem hcInitial_hook {μ : YoungDiagram} (hook : HCSignedHook μ.cells) :
    HCHookAdmissible μ (hcHookGrid hook) := by
  intro c hc
  simpa only [hcHookGrid, dif_pos hc] using (hook ⟨c,hc⟩).property

theorem hcReverseState_initial {μ : YoungDiagram} {k : ℕ} (T : HCTableau μ k)
    (hook : HCSignedHook μ.cells) :
    HCReverseState μ k (hcColumnOrder μ.cells) (hcTableauGrid T) (hcHookGrid hook) := by
  have hooks := hcInitial_hook hook
  refine ⟨?_,hooks,?_,?_,?_,?_⟩
  · intro a ha b hb edge
    have bm : b ∈ μ := hcColumnOrder_mem.mp hb
    rcases edge with rfl | rfl
    · have h : T.entry a.1 a.2 ≤ T.entry a.1 (a.2+1) := T.rows (Nat.lt_succ_self a.2) bm
      exact sub_le_sub_right h (a.1:ℤ)
    · have h : T.entry a.1 a.2 < T.entry (a.1+1) a.2 := T.cols (Nat.lt_succ_self a.1) bm
      change T.entry a.1 a.2 - (a.1:ℤ) ≤ T.entry (a.1+1) a.2 - ((a.1+1:ℕ):ℤ)
      omega
  · intro c h
    have outside : c ∉ μ.cells := fun hm => h (hcColumnOrder_mem.mpr hm)
    simp [hcHookGrid,outside]
  · intro c member notListed
    exact False.elim (notListed (hcColumnOrder_mem.mpr member))
  · intro c outside
    exact T.outside c.1 c.2 outside
  · intro p rest head
    have member : p ∈ μ := hcColumnOrder_mem.mp (head.symm ▸ List.mem_cons_self)
    have initial := hcColumnOrder_first head
    rw [initial] at member ⊢
    exact hcPivotData_first member hooks (hcOC_initial T)

/-- Complete the actual remaining backward scan and reconstruct the old
two grids by replaying exactly the same insertions in reverse order. -/
theorem hcFinishReverseScan {μ : YoungDiagram} {k : ℕ} (cells : List Cell) (t h : HCGrid)
    (layout : HCSuffixLayout μ cells) (state : HCReverseState μ k cells t h) :
    ∃ out : HCGrid,
      (∀ z ∈ μ.cells, 1+(z.1:ℤ)-z.2 ≤ out z ∧ out z ≤ k) ∧
      (∀ z ∉ μ.cells, out z = 1) ∧
      cells.foldlM (hcExtract μ.cells) (t,h) = some (out, fun _ => 0) ∧
      cells.foldr (fun c st => hcInsert μ.cells st c) (out, fun _ => 0) = (t,h) := by
  induction cells generalizing t h with
  | nil =>
    have zero : h = fun _ => 0 := funext fun z => state.cleared z (by simp)
    refine ⟨t, fun z hm => state.fixed z hm (by simp), state.outside, ?_, ?_⟩ <;>
      simp [zero]
  | cons p tail ih =>
    obtain ⟨t',h',step,undo,next⟩ := hcReverseState_step layout state
    obtain ⟨out,bounds,outside,done,replay⟩ := ih t' h' layout.tail next
    refine ⟨out,bounds,outside,?_,?_⟩
    · rw [List.foldlM_cons]
      change (hcExtract μ.cells (t,h) p).bind
        (fun init => tail.foldlM (hcExtract μ.cells) init) = some (out,fun _ => 0)
      rw [step]
      exact done
    · simpa only [List.foldr_cons,replay] using undo

/-- Arbitrary genuine bounded tableaux and hook tabloids have a preimage
under the actual forward algorithm. The preimage is exactly the output of
the full inverse scan, whose final hook grid is zero on every coordinate. -/
theorem hcBackward_typed {μ : YoungDiagram} {k : ℕ} (T : HCTableau μ k)
    (hook : HCSignedHook μ.cells) :
    ∃ c : HCSignedContent k μ.cells,
      hcBackward μ.cells (hcTableauGrid T) (hcHookGrid hook) = some (hcContentGrid c, fun _ => 0) ∧
      hcForward μ.cells (hcContentGrid c) = (hcTableauGrid T,hcHookGrid hook) := by
  obtain ⟨out,bounds,off,back,forward⟩ := hcFinishReverseScan (hcColumnOrder μ.cells)
    (hcTableauGrid T) (hcHookGrid hook) (hcColumnOrder_layout μ) (hcReverseState_initial T hook)
  refine ⟨hcContentOfOutput μ k out bounds, ?_, ?_⟩
  · simpa only [hcBackward,hcContentGrid_output μ k out bounds off] using back
  · simpa only [hcForward,List.foldl_reverse,hcContentGrid_output μ k out bounds off] using forward

end TableauFleet

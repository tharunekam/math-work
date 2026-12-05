import HookFormula

namespace TableauFleet

theorem card_transpose_filter (μ : YoungDiagram) (P : Cell → Prop) [DecidablePred P] :
    (μ.transpose.cells.filter (fun c => P c.swap)).card = (μ.cells.filter P).card := by
  apply Finset.card_bij (fun c _ => c.swap)
  · intro c hc
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨YoungDiagram.mem_transpose.mp hm,hp⟩
  · intro c _ e _ he
    simpa only [Prod.swap_swap] using congrArg Prod.swap he
  · intro c hc
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hc
    have ht : c.swap ∈ μ.transpose := YoungDiagram.mem_transpose.mpr (by simpa using hm)
    exact ⟨c.swap,Finset.mem_filter.mpr ⟨ht,by simpa using hp⟩,Prod.swap_swap c⟩

/-- Transposition exchanges the right arm and the lower leg of each hook. -/
theorem hookLength_transpose (μ : YoungDiagram) (c : Cell) :
    hookLength μ.transpose.cells c.swap = hookLength μ.cells c := by
  obtain ⟨i,j⟩ := c
  have hr := card_transpose_filter μ (fun x => x.2 = j ∧ i < x.1)
  have hl := card_transpose_filter μ (fun x => x.1 = i ∧ j < x.2)
  change (μ.transpose.cells.filter (fun x => x.1 = j ∧ i < x.2)).card =
    (μ.cells.filter (fun x => x.2 = j ∧ i < x.1)).card at hr
  change (μ.transpose.cells.filter (fun x => x.2 = i ∧ j < x.1)).card =
    (μ.cells.filter (fun x => x.1 = i ∧ j < x.2)).card at hl
  unfold hookLength
  change 1 + (μ.transpose.cells.filter (fun x => x.1 = j ∧ i < x.2)).card +
    (μ.transpose.cells.filter (fun x => x.2 = i ∧ j < x.1)).card =
    1 + (μ.cells.filter (fun x => x.1 = i ∧ j < x.2)).card +
      (μ.cells.filter (fun x => x.2 = j ∧ i < x.1)).card
  omega

/-- Reindex hook entries by the actual transpose of each cell. -/
def transposeHookTabloid (μ : YoungDiagram) :
    HookTabloid μ.transpose.cells ≃ HookTabloid μ.cells where
  toFun h c := Fin.cast (hookLength_transpose μ c.val)
    (h ⟨c.val.swap,YoungDiagram.mem_transpose.mpr (by
      rw [Prod.swap_swap]
      exact (YoungDiagram.mem_cells c.val).mp c.property)⟩)
  invFun h c := Fin.cast (by simpa using (hookLength_transpose μ c.val.swap).symm)
    (h ⟨c.val.swap,YoungDiagram.mem_transpose.mp c.property⟩)
  left_inv h := by
    funext c
    apply Fin.ext
    rfl
  right_inv h := by
    funext c
    apply Fin.ext
    rfl

end TableauFleet

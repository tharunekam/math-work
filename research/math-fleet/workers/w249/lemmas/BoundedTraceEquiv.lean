import HookContentForward
import ForwardPadding
import ReverseScan

namespace TableauFleet

/-- Hook recording changes entries only in the active column between the
pivot and the final row. Every such position lies inside the diagram. -/
private theorem hcInsert_outside_hook {μ : YoungDiagram} (st : HCGrid × HCGrid)
    (p : Cell) (hp : p ∈ μ) (z : Cell) (hz : z ∉ μ) :
    (hcInsert μ.cells st p).2 z = st.2 z := by
  obtain ⟨endpoint,rows,cols,_⟩ := hcWalk_preserves μ.cells (hcFuel μ.cells) st.1 p hp
  cases he : hcForwardWalk μ.cells (hcFuel μ.cells) st.1 p with
  | mk t last =>
    rw [he] at endpoint rows cols
    change last ∈ μ at endpoint
    change p.2 ≤ last.2 at cols
    by_cases col : z.2 = p.2
    · have outside : ¬ (p.1 ≤ z.1 ∧ z.1 ≤ last.1) := by
        intro hr
        apply hz
        exact μ.up_left_mem hr.2 (col.trans_le cols) endpoint
      have same : (z.1,p.2) = z := Prod.ext rfl col.symm
      simpa [hcInsert,he,col,hcRecord,outside] using congrArg st.2 same
    · simp [hcInsert,he,col]

private theorem hcForward_outside_hook {μ : YoungDiagram} (t : HCGrid) (z : Cell) (hz : z ∉ μ) :
    (hcForward μ.cells t).2 z = 0 := by
  have fold (pivots : List Cell) (enrolled : ∀ c ∈ pivots, c ∈ μ)
      (st : HCGrid × HCGrid) : (pivots.foldl (hcInsert μ.cells) st).2 z = st.2 z := by
    induction pivots generalizing st with
    | nil => rfl
    | cons p rest ih =>
      have hr : ∀ c ∈ rest, c ∈ μ := fun c hc => enrolled c (List.mem_cons_of_mem p hc)
      have hp := enrolled p List.mem_cons_self
      exact (ih hr (hcInsert μ.cells st p)).trans (hcInsert_outside_hook st p hp z hz)
  exact fold _ (fun c hc => hcColumnOrder_mem.mp (List.mem_reverse.mp hc)) _

theorem hcForwardTyped_raw {μ : YoungDiagram} {k : ℕ} (c : HCSignedContent k μ.cells) :
    hcForward μ.cells (hcContentGrid c) =
      (hcTableauGrid (hcForwardTyped c).1,hcHookGrid (hcForwardTyped c).2) := by
  let input := hcContentGrid c
  have pad : gridPad μ.cells (fun _ => 1) input = input := by
    funext z
    by_cases hm : z ∈ μ.cells <;> simp [input,gridPad,hcContentGrid,hm]
  have he := hcForward_gridPad μ.cells (fun _ => 1) input
  rw [pad] at he
  apply Prod.ext
  · funext z
    obtain ⟨i,j⟩ := z
    change (hcForward μ.cells input).1 (i,j) =
      (if (i,j) ∈ μ.cells then (hcForward μ.cells input).1 (i,j) else 1)
    by_cases hm : (i,j) ∈ μ.cells
    · simp [hm]
    · have h := congrFun (congrArg Prod.fst he) (i,j)
      simpa only [gridPadState,gridPad,if_neg hm] using h
  · funext z
    by_cases hm : z ∈ μ.cells
    · simp only [hcHookGrid,dif_pos hm]
      rfl
    · simpa only [hcHookGrid,dif_neg hm] using hcForward_outside_hook input z hm

theorem hcContentGrid_injective (μ : YoungDiagram) (k : ℕ) :
    Function.Injective (@hcContentGrid μ k) := by
  intro c d eq
  funext z
  apply Subtype.ext
  have h := congrFun eq z.val
  simpa only [hcContentGrid,dif_pos z.property] using h

private def hcOutputGrid {μ : YoungDiagram} {k : ℕ}
    (v : HCTableau μ k × HCSignedHook μ.cells) : HCGrid × HCGrid :=
  (hcTableauGrid v.1,hcHookGrid v.2)

private theorem hcOutputGrid_injective (μ : YoungDiagram) (k : ℕ) :
    Function.Injective (@hcOutputGrid μ k) := by
  rintro ⟨T,h⟩ ⟨S,g⟩ eq
  apply Prod.ext
  · apply HCTableau.ext
    funext i j
    exact congrFun (congrArg Prod.fst eq) (i,j)
  · funext z
    apply Subtype.ext
    have he := congrFun (congrArg Prod.snd eq) z.val
    simpa only [hcOutputGrid,hcHookGrid,dif_pos z.property] using he

/-- Construct an equivalence with the literal forward and backward HC
algorithms. Uniqueness of the inverse follows by recovering the complete
signed content grid from the sorted pair. -/
noncomputable def hcTrace_from_left (μ : YoungDiagram) (k : ℕ)
    (left : ∀ t : HCGrid, hcBackward μ.cells (hcForward μ.cells t).1 (hcForward μ.cells t).2 =
      some (t,fun _ => 0)) : HCTraceEquiv μ k := by
  classical
  let inv (y : HCTableau μ k × HCSignedHook μ.cells) : HCSignedContent k μ.cells :=
    Classical.choose (hcBackward_typed y.1 y.2)
  have back (y : HCTableau μ k × HCSignedHook μ.cells) :
      hcBackward μ.cells (hcTableauGrid y.1) (hcHookGrid y.2) =
        some (hcContentGrid (inv y),fun _ => 0) :=
    (Classical.choose_spec (hcBackward_typed y.1 y.2)).1
  have right (y : HCTableau μ k × HCSignedHook μ.cells) : hcForwardTyped (inv y)=y := by
    apply hcOutputGrid_injective μ k
    exact (hcForwardTyped_raw (inv y)).symm.trans
      (Classical.choose_spec (hcBackward_typed y.1 y.2)).2
  have restore (c : HCSignedContent k μ.cells) : inv (hcForwardTyped c)=c := by
    have he := left (hcContentGrid c)
    rw [hcForwardTyped_raw c] at he
    have same := Option.some.inj ((back (hcForwardTyped c)).symm.trans he)
    exact hcContentGrid_injective μ k (congrArg Prod.fst same)
  refine ⟨⟨hcForwardTyped,inv,restore,right⟩,?_,?_⟩
  · exact hcForwardTyped_raw
  · intro t h
    exact back (t,h)

end TableauFleet

import RowFreeThreshold
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace OrdinalRay

open Set SimpleGraph Cardinal
open scoped Cardinal

/-- Extending a graph by isolated vertices preserves raylessness. -/
theorem rayless_map_embedding {X Y : Type} (e : X ↪ Y) (G : SimpleGraph X)
    (rayless : ¬ HasRay G) : ¬ HasRay (G.map e) := by
  classical
  rintro ⟨p, inj, step⟩
  have lift (n : ℕ) : ∃ x, e x = p n := by
    obtain ⟨x, _, _, hx, _⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
    exact ⟨x, hx⟩
  choose q hq using lift
  refine rayless ⟨q, fun i j eq => inj ((hq i).symm.trans ((congrArg e eq).trans (hq j))), ?_⟩
  intro n
  obtain ⟨x, y, edge, hx, hy⟩ := (SimpleGraph.map_adj e G _ _).mp (step n)
  rwa [← e.injective (hx.trans (hq n).symm), ← e.injective (hy.trans (hq (n + 1)).symm)]

/-- The exact whole-row threshold localizes to a preassigned family J, no
matter how many other rows the ambient set has. -/
theorem full_prescribed_noninteracting_rows_iff {I V : Type} (infinite : ℵ₀ ≤ #V) (J : Set I) :
    (∀ G : SimpleGraph (I ×ₗ V), ¬ HasRay G →
      ∃ S : Set I, S ⊆ J ∧ #S = #J ∧ (rowInteraction G).IsIndepSet S) ↔
    #J ≤ 1 ∨ Order.succ (#V) < #J := by
  classical
  constructor
  · intro force
    by_cases big : Order.succ (#V) < #J
    · exact Or.inr big
    left
    obtain ⟨H, rayless, cross⟩ := (rayless_complete_rows_iff (I := J) infinite).2
      (le_of_not_gt big)
    let e : (J ×ₗ V) ↪ (I ×ₗ V) :=
      ⟨fun z => toLex ((ofLex z).1.val, (ofLex z).2), by
        intro x y eq
        exact ofLex.injective (Prod.ext
          (Subtype.ext (congrArg (fun z : I ×ₗ V => (ofLex z).1) eq))
          (congrArg (fun z : I ×ₗ V => (ofLex z).2) eq))⟩
    obtain ⟨S, sub, full, independent⟩ := force (H.map e) (rayless_map_embedding e H rayless)
    rw [← full]
    apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
    intro i hi j hj
    by_contra ne
    let a : J := ⟨i, sub hi⟩
    let b : J := ⟨j, sub hj⟩
    obtain ⟨x,y,edge⟩ := cross a b (fun eq => ne (congrArg Subtype.val eq))
    exact independent hi hj ne ⟨ne, x, y, (SimpleGraph.map_adj e H _ _).mpr
      ⟨toLex (a,x), toLex (b,y), edge, rfl, rfl⟩⟩
  · rintro (tiny | big) G rayless
    · have sub := Cardinal.mk_le_one_iff_set_subsingleton.mp tiny
      exact ⟨J, Subset.rfl, rfl, fun i hi j hj ne => (ne (sub hi hj)).elim⟩
    · exact noninteracting_rows_above_successor infinite le_rfl G rayless J big

end OrdinalRay

#print axioms OrdinalRay.rayless_map_embedding
#print axioms OrdinalRay.full_prescribed_noninteracting_rows_iff

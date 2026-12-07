import HighStarPhysical
import StarPlacement
import StarData

/-! The independently reconstructed high-degree star certificate and its semantic closure. -/

namespace W402.DegreeStar

open SimpleGraph W402.GrowthProgram W402.OrientedMemo W402.MemoProof

noncomputable def starProgram : Program Board (Nat → Nat) :=
  (orientedProgram W402.StarData.retain W402.StarData.includeLong
    W402.StarData.pivotWord W402.StarData.referenceWord).closeWhen markedHigh

private theorem star_stable : Stable star := by
  have symmetric : ∀ i j : Fin 22, adjacent star i.val j.val = true →
      adjacent star j.val i.val = true := by decide +kernel
  exact ⟨by decide, fun i j hi hj edge => symmetric ⟨i, hi⟩ ⟨j, hj⟩ edge⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_star_check :
    starProgram.check 18 star 287063 315621675146929022 = true := by
  decide +kernel

theorem star_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b) :
    ¬ Nonempty (Placement G.Adj a b star) :=
  high_star_impossible world apart W402.StarData.retain W402.StarData.includeLong
    W402.StarData.pivotWord W402.StarData.referenceWord 18 star 287063 315621675146929022
    star_stable finite_star_check

end W402.DegreeStar

#print axioms W402.DegreeStar.finite_star_check
#print axioms W402.DegreeStar.star_unrealizable

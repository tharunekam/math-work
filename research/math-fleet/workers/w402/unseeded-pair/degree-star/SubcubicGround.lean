import SubcubicPhysical
import SubcubicData

/-! The finite reflected certificate for the degree-three alternative. -/

namespace W402.DegreeStar

open W402.GrowthProgram W402.MemoProof W402.OrientedMemo
open SimpleGraph

def initial : Board := ⟨2, 0⟩

noncomputable def subcubicProgram : Program Board (Nat → Nat) :=
  (orientedProgram W402.SubcubicData.retain W402.SubcubicData.includeLong
    W402.SubcubicData.pivotWord W402.SubcubicData.referenceWord).filterChildren fits

theorem initial_stable : Stable initial := by
  refine ⟨by decide, ?_⟩
  intro first second _ _ edge
  simp [initial, adjacent] at edge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_subcubic_check :
    subcubicProgram.check 18 initial 16270 17887966248609204 = true := by
  decide +kernel

theorem subcubic_unrealizable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (world : World G a b true) (apart : ¬ G.Adj a b)
    (order : Fintype.card V ≤ 20) (degrees : ∀ v, G.degree v ≤ 3) :
    ¬ Nonempty (Placement G.Adj a b initial) :=
  restricted_impossible world apart order degrees W402.SubcubicData.retain
    W402.SubcubicData.includeLong W402.SubcubicData.pivotWord W402.SubcubicData.referenceWord
    18 initial 16270 17887966248609204 initial_stable finite_subcubic_check

end W402.DegreeStar

#print axioms W402.DegreeStar.finite_subcubic_check
#print axioms W402.DegreeStar.subcubic_unrealizable

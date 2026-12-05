import FleetHelpers.FourteenPilotLeaf00
import FleetHelpers.FourteenPilotLeaf01
import FleetHelpers.FourteenPilotLeaf02
import FleetHelpers.FourteenPilotLeaf03
import FleetHelpers.FourteenPilotLeaf04
import FleetHelpers.FourteenPilotLeaf09
import FleetHelpers.FourteenPilotLeaf10
import FleetHelpers.FourteenPilotLeaf11
import FleetHelpers.FourteenPilotLeaf12
import FleetHelpers.FourteenPilotLeaf13
import FleetHelpers.FourteenPilotLeaf14
import FleetHelpers.FourteenPilotLeaf20
import FleetHelpers.FourteenPilotLeaf21
import FleetHelpers.FourteenPilotLeaf23
import FleetHelpers.FourteenPilotLeaf24
import FleetHelpers.FourteenPilotLeaf25
import FleetHelpers.FourteenPilotLeaf27
import FleetHelpers.FourteenPilotLeaf28
import FleetHelpers.FourteenPilotLeaf30
import FleetHelpers.FourteenPilotLeaf31
import FleetHelpers.FourteenPilotLeaf32
import FleetHelpers.FourteenPilotLeaf38
import FleetHelpers.FourteenPilotLeaf39

namespace FleetHelpers.FourteenPilot
open FleetHelpers.DualCertificate FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem v5 : check cx5 t5 = true := Bool.and_eq_true_iff.mpr ⟨v3,v4⟩
private theorem v6 : check cx6 t6 = true := Bool.and_eq_true_iff.mpr ⟨v2,v5⟩
private theorem v7 : check cx7 t7 = true := Bool.and_eq_true_iff.mpr ⟨v1,v6⟩
private theorem v8 : check cx8 t8 = true := Bool.and_eq_true_iff.mpr ⟨v0,v7⟩
private theorem v15 : check cx15 t15 = true := Bool.and_eq_true_iff.mpr ⟨v13,v14⟩
private theorem v16 : check cx16 t16 = true := Bool.and_eq_true_iff.mpr ⟨v12,v15⟩
private theorem v17 : check cx17 t17 = true := Bool.and_eq_true_iff.mpr ⟨v11,v16⟩
private theorem v18 : check cx18 t18 = true := Bool.and_eq_true_iff.mpr ⟨v10,v17⟩
private theorem v19 : check cx19 t19 = true := Bool.and_eq_true_iff.mpr ⟨v9,v18⟩
private theorem v22 : check cx22 t22 = true := Bool.and_eq_true_iff.mpr ⟨v20,v21⟩
private theorem v26 : check cx26 t26 = true := Bool.and_eq_true_iff.mpr ⟨v24,v25⟩
private theorem v29 : check cx29 t29 = true := Bool.and_eq_true_iff.mpr ⟨v27,v28⟩
private theorem v33 : check cx33 t33 = true := Bool.and_eq_true_iff.mpr ⟨v31,v32⟩
private theorem v34 : check cx34 t34 = true := Bool.and_eq_true_iff.mpr ⟨v30,v33⟩
private theorem v35 : check cx35 t35 = true := Bool.and_eq_true_iff.mpr ⟨v29,v34⟩
private theorem v36 : check cx36 t36 = true := Bool.and_eq_true_iff.mpr ⟨v26,v35⟩
private theorem v37 : check cx37 t37 = true := Bool.and_eq_true_iff.mpr ⟨v23,v36⟩
private theorem v40 : check cx40 t40 = true := Bool.and_eq_true_iff.mpr ⟨v38,v39⟩
private theorem v41 : check cx41 t41 = true := Bool.and_eq_true_iff.mpr ⟨v37,v40⟩
private theorem v42 : check cx42 t42 = true := Bool.and_eq_true_iff.mpr ⟨v22,v41⟩
private theorem v43 : check cx43 t43 = true := Bool.and_eq_true_iff.mpr ⟨v19,v42⟩
private theorem v44 : check cx44 t44 = true := Bool.and_eq_true_iff.mpr ⟨v8,v43⟩

theorem reject (x : List Int) (h : Holds (input model cuts) x) : False := sound t44 v44 h

theorem classify (m : Nat) (count : (present model.size m).length = required)
    (hit : ∀ q ∈ model.clauses, ∃ i ∈ q, i < model.size ∧ m.testBit i = false)
    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount model.size m d.star) :
    ∃ a ∈ model.listed, present model.size a = present model.size m := by
  apply DegreeCertificate.forced_link model cuts m reject
  · rw [count]
    decide
  · rw [count]
    decide
  · exact hit
  · exact degrees

theorem no_link (m : Nat) (count : (present model.size m).length = required)
    (hit : ∀ q ∈ model.clauses, ∃ i ∈ q, i < model.size ∧ m.testBit i = false)
    (degrees : ∀ d ∈ cuts, d.minimum ≤ degreeCount model.size m d.star) : False := by
  obtain ⟨a,ha,_⟩ := classify m count hit degrees
  exact List.not_mem_nil ha

#print axioms classify
end FleetHelpers.FourteenPilot

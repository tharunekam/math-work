import NearPrefix

namespace FourTermInterval.NeighborPacking.Pilot1191

set_option maxHeartbeats 0
set_option maxRecDepth 32768

def bucket : List Nat := [3117446311,3988812967]

theorem complete : Extrema.classify Extrema.caps bucket 20 12 [10,7,5,2,1,0] 1191 11 = true := by decide +kernel

private def w0 : OneWitness := ⟨3117446311,(.split 34 (.conflict 13 7) (.split 42 (.conflict 0 14) (.split 35 (.conflict 23 4) (.split 36 (.conflict 12 8) (.split 33 (.conflict 27 2) (.split 40 (.conflict 13 9) (.split 32 (.conflict 20 4) (.split 47 (.packing [(20,9),(23,8),(7,15),(13,14),(44,1),(47,1)]) (.split 52 (.packing [(7,15),(10,14),(7,16),(43,3),(50,1)]) (.packing [(24,7),(7,16),(31,6),(44,2)]))))))))))⟩

private theorem pass0 : oneOK 32 0 58 30 w0 = true := by
  change Packing.check 58 30 _ (fixed 32 0 3117446311 true) (fixed 32 0 3117446311 false) = true
  rw [show fixed 32 0 3117446311 true = [0,1,2,5,7,10,12,13,14,20,22,23,24,27,28,29,31] from by decide +kernel]
  rw [show fixed 32 0 3117446311 false = [3,4,6,8,9,11,15,16,17,18,19,21,25,26,30] from by decide +kernel]
  decide +kernel

private def w1 : OneWitness := ⟨3988812967,(.packing [(29,1),(27,2),(22,4),(23,4),(0,12),(14,8),(0,13),(13,9),(23,7),(13,14),(12,15),(45,1),(49,1)])⟩

private theorem pass1 : oneOK 32 0 58 30 w1 = true := by
  change Packing.check 58 30 _ (fixed 32 0 3988812967 true) (fixed 32 0 3988812967 false) = true
  rw [show fixed 32 0 3988812967 true = [0,1,2,5,7,10,12,13,14,22,23,24,26,27,29,30,31] from by decide +kernel]
  rw [show fixed 32 0 3988812967 false = [3,4,6,8,9,11,15,16,17,18,19,20,21,25,28] from by decide +kernel]
  decide +kernel

private def table : List OneWitness := [w0,w1]

private theorem checked : table.all (oneOK 32 0 58 30) = true := by
  simp only [table, List.all_cons, List.all_nil, pass0, pass1, Bool.and_true]

private theorem codes : table.map OneWitness.code = bucket := by decide +kernel

/-- Every selector meeting this prefix and residual count has the claimed union bound. -/
theorem upper58 {s : Nat → Bool} (h : Free s 58)
    (prefix_eq : Extrema.mask s 0 12 = 1191)
    (yes : ∀ j ∈ ([10,7,5,2,1,0] : List Nat), s j = true)
    (enough : 11 ≤ count s 12 20) : count s 0 58 ≤ 30 := by
  have hf : Free s 32 := by
    intro a d hd hi
    exact h a d hd (by omega)
  have mem := prefix_member hf (by decide : 12+20=32) prefix_eq yes enough complete
  rw [← codes] at mem
  exact fromOne mem checked (by decide) h (Extrema.mask_testBit s 0 32)

#print axioms upper58

end FourTermInterval.NeighborPacking.Pilot1191

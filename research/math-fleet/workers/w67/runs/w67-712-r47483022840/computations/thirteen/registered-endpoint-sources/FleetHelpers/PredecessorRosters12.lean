import FleetHelpers.PredecessorRosters12Data00
import FleetHelpers.PredecessorRosters12Data01
import FleetHelpers.PredecessorRosters12Data02
import FleetHelpers.PredecessorRosters12Data03
import FleetHelpers.PredecessorRosters12Data04
import FleetHelpers.PredecessorRosters12Data05
import FleetHelpers.PredecessorRosters12Data06
import FleetHelpers.PredecessorRosters12Data07
import FleetHelpers.PredecessorRosters12Data08
import FleetHelpers.PredecessorRosters12Data09
import FleetHelpers.PredecessorRosters12Data10
import FleetHelpers.PredecessorRosters12Data11
import FleetHelpers.PredecessorRosters12Data12
import FleetHelpers.PredecessorRosters12Data13
import FleetHelpers.PredecessorRosters12Data14
import FleetHelpers.PredecessorRosters12Data15
import FleetHelpers.PredecessorRosters12Data16
import FleetHelpers.PredecessorRosters12Data17
import FleetHelpers.PredecessorRosters12Data18
import FleetHelpers.PredecessorRosters12Data19

namespace FleetHelpers.PredecessorRosters12

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def all12 : List Nat := (layer00 ++ (layer01 ++ (layer02 ++ (layer03 ++ (layer04 ++ (layer05 ++ (layer06 ++ (layer07 ++ (layer08 ++ (layer09 ++ (layer10 ++ (layer11 ++ (layer12 ++ (layer13 ++ (layer14 ++ (layer15 ++ (layer16 ++ (layer17 ++ (layer18 ++ layer19)))))))))))))))))))
def upper12 : List Nat := (highBlock0 ++ (highBlock1 ++ (highBlock2 ++ (highBlock3 ++ (highBlock4 ++ highBlock5)))))
def r134 : List Nat := all12.take 4881
def r135 : List Nat := upper12.take 89
def r136 : List Nat := upper12.drop 89
theorem upper_in_all {b : Nat} (hb : b ∈ upper12) : b ∈ all12 := by
  have overlap : ∀ t ∈ upper12, t ∈ tail := by decide +kernel
  have hl : b ∈ layer19 := List.mem_append.mpr (Or.inr (overlap b hb))
  exact (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hl))))))))))))))))))))))))))))))))))))))

theorem lengths : r134.length = 4881 ∧ r135.length = 89 ∧ r136.length = 4 := by
  decide +kernel

end FleetHelpers.PredecessorRosters12

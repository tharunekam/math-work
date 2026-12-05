import FleetHelpers.SixColorPage00
import FleetHelpers.SixColorPage01
import FleetHelpers.SixColorPage02
import FleetHelpers.SixColorPage03
import FleetHelpers.SixColorPage04
import FleetHelpers.SixColorPage05
import FleetHelpers.SixColorPage06
import FleetHelpers.SixColorPage07
import FleetHelpers.SixColorPage08
import FleetHelpers.SixColorPage09
import FleetHelpers.SixColorPage10
import FleetHelpers.SixColorPage11
import FleetHelpers.SixColorPage12
import FleetHelpers.SixColorPage13
import FleetHelpers.SixColorPage14
import FleetHelpers.SixColorPage15

namespace FleetHelpers.SixColorMasks

private theorem pages (p : Nat) (h : p<16) : testPage p=true := by
  match p with
  | 0 => exact page0
  | 1 => exact page1
  | 2 => exact page2
  | 3 => exact page3
  | 4 => exact page4
  | 5 => exact page5
  | 6 => exact page6
  | 7 => exact page7
  | 8 => exact page8
  | 9 => exact page9
  | 10 => exact page10
  | 11 => exact page11
  | 12 => exact page12
  | 13 => exact page13
  | 14 => exact page14
  | 15 => exact page15
  | q+16 => omega

/-- All 4096 label-fixed orientations with omitted pairs 01, 23, and
45, outdegree two at every color, and no tetrahedron in their maximal
template have been classified. -/
theorem exact_listing (m : Nat) (h : m<4096) : good m = winners.contains m := by
  have p := pages (m/256) (by omega)
  have c := List.all_eq_true.mp p (m/32%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have index1 : m/256*8+m/32%8 = m/32 := by omega
  change testChunk (m/256*8+m/32%8) = true at c
  rw [index1] at c
  have r := List.all_eq_true.mp c (m%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have index2 : m/32*32+m%32=m := by omega
  change (good (m/32*32+m%32) == winners.contains (m/32*32+m%32)) = true at r
  rw [index2] at r
  simpa using r

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem listed_scores : winners.all (fun m => symmetric m && orderedEdges m == 120) = true := by
  decide +kernel

theorem cyclic_quotients : winners.filter pureBlocks = [204,3891] := by decide +kernel

/-- Mask 412 supplies a six-color uniform equality example. Its quotient
by the unique omitted matching has mixed directions between blocks. -/
theorem mixed_example : good 412 = true ∧ symmetric 412 = true ∧
    orderedEdges 412 = 120 ∧ pureBlocks 412 = false := by decide +kernel

#print axioms exact_listing
#print axioms listed_scores
#print axioms cyclic_quotients
#print axioms mixed_example
end FleetHelpers.SixColorMasks

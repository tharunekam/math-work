import PointCore

namespace Packing33Pilot
private def target3 : List CellId := [957,959,991,993,1023,1024,1025,1027,1056,1057,1059]
private def nodes3 : Array (Nat × Nat) := #[(1056,1),(1024,4),(1024,5),(1023,8),(1057,9),(957,9),(957,10),(991,11),(991,12),(1025,12),(1059,13),(959,14),(993,14),(1027,14),(993,16),(959,16),(993,17)]
private def tree3 : PointTree := fun i =>
  let row := (nodes3[i]?).getD (0,0)
  (cellOfCode row.1,row.2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem pointCutControl3 : pointCheck target3 tree3 7 0 [] = true := by
  decide +kernel
end Packing33Pilot

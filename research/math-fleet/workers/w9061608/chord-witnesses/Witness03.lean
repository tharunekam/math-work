import WitnessRoutes

namespace W402.LongestPath.Fixed.LocalCertificate.WitnessOrder03
open W402.LongestPath.Fixed.LocalCertificate

private def board0 : PackedBoard := ⟨3, 0x200001400002, 0⟩
private def board1 : PackedBoard := ⟨3, 0x300001400006, 0⟩
private def board2 : PackedBoard := ⟨3, 0x300001400006, 1⟩

set_option maxRecDepth 10000 in
private theorem excluded2 : Excluded 3 board2 :=
  WitnessRoutes.split 3 board2 ⟨1, by decide⟩ [[0,2,1]] [] (by decide +kernel)
    [] (by rfl) trivial
set_option maxRecDepth 10000 in
private theorem excluded1 : Excluded 3 board1 :=
  WitnessRoutes.split 3 board1 ⟨0, by decide⟩ [[0,1,2]] [] (by decide +kernel)
    [board2] (by rfl) ⟨excluded2, trivial⟩
set_option maxRecDepth 10000 in
private theorem excluded0 : Excluded 3 board0 :=
  WitnessRoutes.split 3 board0 ⟨0, by decide⟩ [[0,1,2]] [] (by decide +kernel)
    [board1] (by rfl) ⟨excluded1, trivial⟩

theorem root_excluded : Excluded 3 (PackedBoard.pack (pathDiagram 3)) := by
  have root : PackedBoard.pack (pathDiagram 3) = board0 := by rfl
  rw [root]
  exact @excluded0

end W402.LongestPath.Fixed.LocalCertificate.WitnessOrder03

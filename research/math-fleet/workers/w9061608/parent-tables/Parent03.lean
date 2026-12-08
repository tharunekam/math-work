import ParentTable

namespace W402.LongestPath.Fixed.LocalCertificate.ParentTable.T03
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.ParentTable

private def parentp0_1 (_i : Nat) : Nat := 0x47006
private def parent (i : Nat) : Nat := pageRead parentp0_1 i
private def sizep0_1 (_i : Nat) : Nat := 0x1c82
private def size (i : Nat) : Nat := pageRead sizep0_1 i
private def operationp0_1 (_i : Nat) : Nat := 0x20204108
private def operation (i : Nat) : Nat := pageRead operationp0_1 i
private def rawp0_1 (_i : Nat) : Nat := 0x4400258c
private def raw (i : Nat) : Nat := pageRead rawp0_1 i
private def board := recover ⟨3,0x200001400002,0⟩ parent operation 2
private def word (i : Nat) := expandWord (raw i)
private def move (i : Nat) := readMove 3 2 word size i (operation i)
private def ok (i : Nat) := checkRow 3 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 3 := chunk_sound ok 0 3 (by decide +kernel)
private theorem checked : Span ok 0 3 :=
  s0

theorem root_excluded : Excluded 3 (PackedBoard.pack (pathDiagram 3)) := by
  have root : PackedBoard.pack (pathDiagram 3) = board 2 := by rfl
  rw [root]
  exact table_sound 3 3 board move (fun i h => checked i (Nat.zero_le _) h) 2 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.ParentTable.T03

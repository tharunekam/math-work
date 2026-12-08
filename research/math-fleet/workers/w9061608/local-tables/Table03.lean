import LocalTable

namespace W402.LongestPath.Fixed.LocalCertificate.Table.T03
open W402.LongestPath.Fixed.LocalCertificate
open W402.LongestPath.Fixed.LocalCertificate.Table

private def b0 (i : Nat) : Nat := [0x10001,0x10000,0x0].getD (i-0) 0
private def m0 (i : Nat) : Nat := [0x2,0xc0,0xc0].getD (i-0) 0
private def w0 (i : Nat) : Nat := [0x440,0x820].getD (i-0) 0
private def board (i : Nat) := decodeBoard 3 0x200001400002 (b0 i)
private def move (i : Nat) := decodeMove 3 2 1 w0 i (m0 i)
private def ok (i : Nat) := checkRow 3 board i (move i)

set_option maxRecDepth 10000 in
private theorem s0 : Span ok 0 3 := chunk_sound ok 0 3 (by decide +kernel)
private theorem checked : Span ok 0 3 :=
  s0

theorem root_excluded : Excluded 3 (PackedBoard.pack (pathDiagram 3)) := by
  have root : PackedBoard.pack (pathDiagram 3) = board 2 := by rfl
  rw [root]
  exact table_sound 3 3 board move (fun i h => checked i (Nat.zero_le _) h) 2 (by decide)

end W402.LongestPath.Fixed.LocalCertificate.Table.T03

import SevenFiniteCore

namespace EricksonSevenFinite

set_option maxRecDepth 65536

set_option maxHeartbeats 0

theorem cover_5 : Covered 5 0x8 :=
  (checked (w:=⟨3,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel))

theorem cover_6 : Covered 6 0x38 :=
  (union (union (checked (w:=⟨4,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel)) (checked (w:=⟨3,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel))) (checked (w:=⟨3,3,0,⟨0,1,2,0,0,0,1,0,0⟩⟩) (mask:=0x20) (by decide +kernel)))

theorem cover_7 : Covered 7 0x10 :=
  (checked (w:=⟨4,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel))

theorem cover_9 : Covered 9 0x28 :=
  (union (checked (w:=⟨7,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel)) (checked (w:=⟨4,4,0,⟨0,1,2,0,0,0,1,0,0⟩⟩) (mask:=0x20) (by decide +kernel)))

theorem cover_10 : Covered 10 0x2f8 :=
  (union (union (union (union (checked (w:=⟨3,2,0,⟨2,0,0,0,0,0,2,0,0⟩⟩) (mask:=0x220) (by decide +kernel)) (checked (w:=⟨8,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel))) (checked (w:=⟨4,2,0,⟨1,0,0,0,0,0,2,0,0⟩⟩) (mask:=0x80) (by decide +kernel))) (checked (w:=⟨7,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel))) (checked (w:=⟨4,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (mask:=0x40) (by decide +kernel)))

theorem cover_11 : Covered 11 0x90 :=
  (union (checked (w:=⟨8,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel)) (checked (w:=⟨4,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (mask:=0x80) (by decide +kernel)))

theorem cover_12 : Covered 12 0x228 :=
  (union (union (checked (w:=⟨5,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩) (mask:=0x200) (by decide +kernel)) (checked (w:=⟨10,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel))) (checked (w:=⟨8,1,0,⟨1,1,0,1,0,0,2,0,0⟩⟩) (mask:=0x20) (by decide +kernel)))

theorem cover_13 : Covered 13 0x890 :=
  (union (checked (w:=⟨5,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩) (mask:=0x880) (by decide +kernel)) (checked (w:=⟨10,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel)))

end EricksonSevenFinite

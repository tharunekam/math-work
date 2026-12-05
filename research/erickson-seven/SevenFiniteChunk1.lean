import SevenFiniteCore

namespace EricksonSevenFinite

set_option maxRecDepth 65536

set_option maxHeartbeats 0

theorem cover_17 : Covered 17 0x1228 :=
  (union (union (union (checked (w:=⟨6,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩) (mask:=0x200) (by decide +kernel)) (checked (w:=⟨15,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel))) (checked (w:=⟨4,4,0,⟨0,0,0,0,0,0,2,0,0⟩⟩) (mask:=0x1000) (by decide +kernel))) (checked (w:=⟨13,1,0,⟨1,1,0,1,0,0,2,0,0⟩⟩) (mask:=0x20) (by decide +kernel)))

theorem cover_18 : Covered 18 0x23ef8 :=
  (union (union (union (union (checked (w:=⟨3,3,0,⟨1,2,1,2,0,0,2,0,0⟩⟩) (mask:=0x23448) (by decide +kernel)) (checked (w:=⟨6,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩) (mask:=0x880) (by decide +kernel))) (checked (w:=⟨4,4,0,⟨1,0,0,0,0,0,2,0,0⟩⟩) (mask:=0x200) (by decide +kernel))) (checked (w:=⟨15,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel))) (checked (w:=⟨6,6,0,⟨0,1,2,0,0,0,1,0,0⟩⟩) (mask:=0x20) (by decide +kernel)))

theorem cover_19 : Covered 19 0x2890 :=
  (union (union (checked (w:=⟨4,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩) (mask:=0x2080) (by decide +kernel)) (checked (w:=⟨6,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩) (mask:=0x800) (by decide +kernel))) (checked (w:=⟨16,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel)))

theorem cover_20 : Covered 20 0x21228 :=
  (union (checked (w:=⟨5,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩) (mask:=0x21028) (by decide +kernel)) (checked (w:=⟨6,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩) (mask:=0x200) (by decide +kernel)))

theorem cover_21 : Covered 21 0x82890 :=
  (checked (w:=⟨4,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x82890) (by decide +kernel))

theorem cover_24 : Covered 24 0x121228 :=
  (union (union (checked (w:=⟨7,7,0,⟨0,1,2,0,0,0,1,0,0⟩⟩) (mask:=0x121020) (by decide +kernel)) (checked (w:=⟨22,0,0,⟨1,2,0,0,0,0,0,0,0⟩⟩) (mask:=0x8) (by decide +kernel))) (checked (w:=⟨5,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x200) (by decide +kernel)))

theorem cover_25 : Covered 25 0x282890 :=
  (union (union (checked (w:=⟨4,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x82810) (by decide +kernel)) (checked (w:=⟨5,3,0,⟨0,2,2,1,0,0,2,0,0⟩⟩) (mask:=0x80) (by decide +kernel))) (checked (w:=⟨7,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩) (mask:=0x200000) (by decide +kernel)))

theorem cover_27 : Covered 27 0x1121228 :=
  (union (checked (w:=⟨5,4,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x1021028) (by decide +kernel)) (checked (w:=⟨5,5,0,⟨1,0,0,0,0,0,2,0,0⟩⟩) (mask:=0x100200) (by decide +kernel)))

end EricksonSevenFinite

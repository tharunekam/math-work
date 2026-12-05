import SevenFiniteCore

namespace EricksonSevenFinite

set_option maxRecDepth 65536

set_option maxHeartbeats 0

theorem cover_41 : Covered 41 0x1249121228 :=
  (union (union (checked (w:=⟨8,2,0,⟨2,2,1,2,0,0,1,0,0⟩⟩) (mask:=0x1048021028) (by decide +kernel)) (checked (w:=⟨9,3,0,⟨2,0,1,2,0,0,0,0,0⟩⟩) (mask:=0x1000200) (by decide +kernel))) (checked (w:=⟨8,5,0,⟨2,1,2,1,0,0,0,0,0⟩⟩) (mask:=0x200100000) (by decide +kernel)))

theorem cover_42 : Covered 42 0x24a2282890 :=
  (union (union (union (union (checked (w:=⟨5,5,0,⟨0,2,2,1,0,0,2,0,0⟩⟩) (mask:=0x24a0080880) (by decide +kernel)) (checked (w:=⟨9,3,0,⟨2,1,1,2,0,0,0,0,0⟩⟩) (mask:=0x2000000) (by decide +kernel))) (checked (w:=⟨9,4,0,⟨2,0,1,2,0,0,0,0,0⟩⟩) (mask:=0x2000) (by decide +kernel))) (checked (w:=⟨8,5,0,⟨2,1,2,1,0,0,1,0,0⟩⟩) (mask:=0x200000) (by decide +kernel))) (checked (w:=⟨39,1,0,⟨1,1,0,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel)))

theorem cover_44 : Covered 44 0x21249121228 :=
  (union (checked (w:=⟨6,6,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x21040021028) (by decide +kernel)) (checked (w:=⟨8,6,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (mask:=0x209100200) (by decide +kernel)))

theorem cover_45 : Covered 45 0x424a2282890 :=
  (union (checked (w:=⟨7,3,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x424a2082890) (by decide +kernel)) (checked (w:=⟨7,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x200000) (by decide +kernel)))

theorem cover_47 : Covered 47 0x121249121228 :=
  (union (union (union (checked (w:=⟨10,0,0,⟨2,1,0,0,0,0,0,0,0⟩⟩) (mask:=0x121209100200) (by decide +kernel)) (checked (w:=⟨6,5,0,⟨2,0,1,0,0,0,2,0,0⟩⟩) (mask:=0x40001008) (by decide +kernel))) (checked (w:=⟨11,3,0,⟨1,2,1,0,0,0,2,0,0⟩⟩) (mask:=0x20000) (by decide +kernel))) (checked (w:=⟨7,6,0,⟨1,1,1,1,0,0,2,0,0⟩⟩) (mask:=0x20) (by decide +kernel)))

theorem cover_48 : Covered 48 0x2424a2282890 :=
  (union (checked (w:=⟨10,2,0,⟨2,1,1,0,0,0,0,0,0⟩⟩) (mask:=0x242422280880) (by decide +kernel)) (checked (w:=⟨6,5,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x80002010) (by decide +kernel)))

theorem cover_49 : Covered 49 0x921249121228 :=
  (union (union (union (checked (w:=⟨10,10,0,⟨1,1,2,0,0,0,1,0,0⟩⟩) (mask:=0x921248121000) (by decide +kernel)) (checked (w:=⟨10,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (mask:=0x1000200) (by decide +kernel))) (checked (w:=⟨11,4,0,⟨1,1,1,1,0,0,2,0,0⟩⟩) (mask:=0x20) (by decide +kernel))) (checked (w:=⟨23,22,0,⟨1,2,1,2,0,0,1,0,0⟩⟩) (mask:=0x8) (by decide +kernel)))

theorem cover_50 : Covered 50 0x12424a2282890 :=
  (union (union (checked (w:=⟨10,3,0,⟨2,1,2,0,0,0,0,0,0⟩⟩) (mask:=0x242422280080) (by decide +kernel)) (checked (w:=⟨9,4,0,⟨0,2,0,2,0,0,2,0,0⟩⟩) (mask:=0x1000080002800) (by decide +kernel))) (checked (w:=⟨23,2,0,⟨1,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel)))

end EricksonSevenFinite

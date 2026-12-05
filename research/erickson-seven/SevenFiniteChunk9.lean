import SevenFiniteCore

namespace EricksonSevenFinite

set_option maxRecDepth 65536

set_option maxHeartbeats 0

theorem cover_194 : Covered 194 0x80040400012002009000212020a4820a52424a2282890 :=
  (union (union (union (union (checked (w:=⟨20,2,0,⟨2,1,1,1,0,0,0,0,0⟩⟩) (mask:=0x80040400002002009000212000a0820a4242420200800) (by decide +kernel)) (checked (w:=⟨20,3,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (mask:=0x200000001000080002000) (by decide +kernel))) (checked (w:=⟨18,6,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x100000000000000000400000000002080000) (by decide +kernel))) (checked (w:=⟨17,3,1,⟨2,1,0,2,0,1,2,0,1⟩⟩) (mask:=0x80) (by decide +kernel))) (checked (w:=⟨19,10,0,⟨1,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x10) (by decide +kernel)))

theorem cover_206 : Covered 206 0x2000400202000090010048001088105241052921249121228 :=
  (union (union (checked (w:=⟨17,4,0,⟨2,0,1,0,0,0,2,0,0⟩⟩) (mask:=0x2000400202000090010048001080101241012801240001008) (by decide +kernel)) (checked (w:=⟨20,6,0,⟨2,0,2,0,0,0,0,0,0⟩⟩) (mask:=0x8004000040020009100200) (by decide +kernel))) (checked (w:=⟨14,7,0,⟨2,2,1,1,0,0,2,0,0⟩⟩) (mask:=0x100000020020) (by decide +kernel)))

theorem cover_207 : Covered 207 0x400080040400012002009000212020a4820a52424a2282890 :=
  (union (union (union (checked (w:=⟨17,4,0,⟨2,1,1,0,0,0,2,0,0⟩⟩) (mask:=0x40008004040001200200900021202024820250024a0082810) (by decide +kernel)) (checked (w:=⟨19,5,0,⟨2,2,2,2,0,0,1,0,0⟩⟩) (mask:=0x8000080040002200000) (by decide +kernel))) (checked (w:=⟨16,5,0,⟨2,1,0,2,0,0,2,0,0⟩⟩) (mask:=0x80) (by decide +kernel))) (checked (w:=⟨14,8,0,⟨2,1,1,1,0,0,2,0,0⟩⟩) (mask:=0x200000000000) (by decide +kernel)))

end EricksonSevenFinite

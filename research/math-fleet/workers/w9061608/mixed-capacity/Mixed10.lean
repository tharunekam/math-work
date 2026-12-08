import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed10
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨10,0x40000280000500000a0000140000280000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨10,0x40000280000500000a0000140000280000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨10,0x40000280000500000a0000140000280000500000b00001400006,1⟩
private def b3 : PackedBoard := ⟨10,0x40000280000500000a0000148000280000500000b00009400006,1⟩
private def b4 : PackedBoard := ⟨10,0x40000280000500000a0000148000280000500000b00009400006,17⟩
private def b5 : PackedBoard := ⟨10,0x40000280000500000b0000148000680000500000b00009400006,1⟩
private def b6 : PackedBoard := ⟨10,0x44000280000500000a0000148002280000500000b00009400006,1⟩
private def b7 : PackedBoard := ⟨10,0x40000280000500000a2000140000280000500000b00011400006,1⟩
private def b8 : PackedBoard := ⟨10,0x48000280000500000a2000940000280000500000b00011400006,1⟩
private def b9 : PackedBoard := ⟨10,0x60000280000d00000a2000140000280000500000b00011400006,1⟩
private def b10 : PackedBoard := ⟨10,0x40800280000500000a0000140000280000500000b00081400006,1⟩
private def b11 : PackedBoard := ⟨10,0x40000280000500000a0000144000280000500000b00001400026,0⟩
private def b12 : PackedBoard := ⟨10,0x40000280000500000a0000144000280000500000b00001400026,18⟩
private def b13 : PackedBoard := ⟨10,0x40000280000500000b0000144000680000500000b00001400026,2⟩
private def b14 : PackedBoard := ⟨10,0x44000280000500000a0000144002280000500000b00001400026,2⟩
private def b15 : PackedBoard := ⟨10,0x40000280000500000a1000140000280000500000b00001400046,0⟩
private def b16 : PackedBoard := ⟨10,0x40000280000500000a1000140000280000500000b00001400046,2⟩
private def b17 : PackedBoard := ⟨10,0x40800280000500000a1000140000280000500000b00081400046,0⟩
private def b18 : PackedBoard := ⟨10,0x40400280000500000a0000140000280000500000b00001400206,0⟩
private def b19 : PackedBoard := ⟨10,0x40400280000500000a0000140000280000500000b00001400206,2⟩
private def b20 : PackedBoard := ⟨10,0x40400280000500000a2000140000280000500000b00011400206,0⟩
private def b21 : PackedBoard := ⟨10,0x40000280000500000a0000140000290000500000a00001400012,0⟩
private def b22 : PackedBoard := ⟨10,0x40000280000500000a0000140000290000500000a00001400012,1⟩
private def b23 : PackedBoard := ⟨10,0x42000280000500000a0000140000290008500000a00001400012,1⟩
private def b24 : PackedBoard := ⟨10,0x48000280000500000a0000940000290000500000a00001400012,1⟩
private def b25 : PackedBoard := ⟨10,0x60000280000d00000a0000140000290000500000a00001400012,1⟩
private def b26 : PackedBoard := ⟨10,0x40000280000500000a0000144000290000500000a00001400032,0⟩
private def b27 : PackedBoard := ⟨10,0x40000281000500000a0000140000290000500000a00001400112,0⟩
private def b28 : PackedBoard := ⟨10,0x40000281000500000a0000140000290000500000a00001400112,8⟩
private def b29 : PackedBoard := ⟨10,0x42000281000500000a0000140000290008500000a00001400112,0⟩
private def b30 : PackedBoard := ⟨10,0x40400280000500000a0000140000290000500000a00001400212,0⟩
private def b31 : PackedBoard := ⟨10,0x40400280000500000a0000140000290000500000a00001400212,2⟩
private def b32 : PackedBoard := ⟨10,0x40400280000500000a2000140000290000500000a00011400212,0⟩
private def b33 : PackedBoard := ⟨10,0x40000280000500000a0000144000280000500000a00001400022,0⟩
private def b34 : PackedBoard := ⟨10,0x40000280000500000a0000144000280000500000a00001400022,1⟩
private def b35 : PackedBoard := ⟨10,0x40800280000500000a0000144000280000500000a00081400022,1⟩
private def b36 : PackedBoard := ⟨10,0x40800280000500000a0000144000280000500000a00081400022,65⟩
private def b37 : PackedBoard := ⟨10,0x40800280000500000a4000144000280000500004a00081400022,1⟩
private def b38 : PackedBoard := ⟨10,0x42000280000500000a0000144000280008500000a00001400022,1⟩
private def b39 : PackedBoard := ⟨10,0x42000280000500000a0000144000280008500000a00001400022,513⟩
private def b40 : PackedBoard := ⟨10,0x46000280000500000a0000144002280008500000a00001400022,1⟩
private def b41 : PackedBoard := ⟨10,0x44000280000500000a0000144002280000500000a00001400022,1⟩
private def b42 : PackedBoard := ⟨10,0x44000280000500000a0000144002280000580000a00003400022,1⟩
private def b43 : PackedBoard := ⟨10,0x44000280000508000a0000144002280000500000a00021400022,1⟩
private def b44 : PackedBoard := ⟨10,0x44800280000500000a0000144002280000500000a00081400022,1⟩
private def b45 : PackedBoard := ⟨10,0x60000280000d00000a0000144000280000500000a00001400022,1⟩
private def b46 : PackedBoard := ⟨10,0x40000280000500000a0000144000280000500000b00001400026,0⟩
private def b47 : PackedBoard := ⟨10,0x40000280000500000a0000144000290000500000a00001400032,0⟩
private def b48 : PackedBoard := ⟨10,0x40000280000500000a1000144000280000500000a00001400062,0⟩
private def b49 : PackedBoard := ⟨10,0x40000280000500000a1000144000280000500000a00001400062,2⟩
private def b50 : PackedBoard := ⟨10,0x40000280000500000a1000144000280000580000a00003400062,0⟩
private def b51 : PackedBoard := ⟨10,0x40800280000500000a1000144000280000500000a00081400062,0⟩
private def b52 : PackedBoard := ⟨10,0x40000281000500000a0000144000280000500000a00001400122,0⟩
private def b53 : PackedBoard := ⟨10,0x40000281000500000a0000144000280000500000a00001400122,16⟩
private def b54 : PackedBoard := ⟨10,0x40000281000500000a0000144000290000500000a00001400132,0⟩
private def b55 : PackedBoard := ⟨10,0x44000281000500000a0000144002280000500000a00001400122,0⟩
private def b56 : PackedBoard := ⟨10,0x40400280000500000a0000144000280000500000a00001400222,0⟩
private def b57 : PackedBoard := ⟨10,0x40400280000500000a0000144000280000500000a00001400222,2⟩
private def b58 : PackedBoard := ⟨10,0x40400280000500000a0000144000280000580000a00003400222,0⟩
private def b59 : PackedBoard := ⟨10,0x40400280000500000a000014c000280000500000a00009400222,0⟩
private def b60 : PackedBoard := ⟨10,0x40400280000508000a0000144000280000500000a00021400222,0⟩
private def b61 : PackedBoard := ⟨10,0x40c00280000500000a0000144000280000500000a00081400222,0⟩
private def b62 : PackedBoard := ⟨10,0x40000280000500000a1000140000280000500000a00001400042,0⟩
private def b63 : PackedBoard := ⟨10,0x40000280000500000a1000140000280000500000a00001400042,1⟩
private def b64 : PackedBoard := ⟨10,0x40000280000500000a1000140000280000500000a00001400042,33⟩
private def b65 : PackedBoard := ⟨10,0x40800280000500000a1000140000280000500000a00081400042,33⟩
private def b66 : PackedBoard := ⟨10,0x44000280000500000a1000140002280000500000a00001400042,33⟩
private def b67 : PackedBoard := ⟨10,0x60000280000d00000a1000140000280000500000a00001400042,33⟩
private def b68 : PackedBoard := ⟨10,0x40000280000500000a1000160000280000d00000a00001400042,1⟩
private def b69 : PackedBoard := ⟨10,0x48000280000500000a1000940000280000500000a00001400042,1⟩
private def b70 : PackedBoard := ⟨10,0x40000280000500000a1000140000280000500000b00001400046,0⟩
private def b71 : PackedBoard := ⟨10,0x40000280000500000a1000144000280000500000a00001400062,0⟩
private def b72 : PackedBoard := ⟨10,0x40400280000500000a1000140000280000500000a00001400242,0⟩
private def b73 : PackedBoard := ⟨10,0x40000281000500000a0000140000280000500000a00001400102,0⟩
private def b74 : PackedBoard := ⟨10,0x40000281000500000a0000140000280000500000a00001400102,1⟩
private def b75 : PackedBoard := ⟨10,0x42000281000500000a0000140000280008500000a00001400102,1⟩
private def b76 : PackedBoard := ⟨10,0x44000281000500000a0000140002280000500000a00001400102,1⟩
private def b77 : PackedBoard := ⟨10,0x60000281000d00000a0000140000280000500000a00001400102,1⟩
private def b78 : PackedBoard := ⟨10,0x40000281000500000a0000140000290000500000a00001400112,0⟩
private def b79 : PackedBoard := ⟨10,0x40000281000500000a0000144000280000500000a00001400122,0⟩
private def b80 : PackedBoard := ⟨10,0x40400281000500000a0000140000280000500000a00001400302,0⟩
private def b81 : PackedBoard := ⟨10,0x40400280000500000a0000140000280000500000a00001400202,0⟩
private def b82 : PackedBoard := ⟨10,0x40400280000500000a0000140000280000500000a00001400202,1⟩
private def b83 : PackedBoard := ⟨10,0x40400280000500000a0000140000280000580000a00003400202,1⟩
private def b84 : PackedBoard := ⟨10,0x40400280000500000a0000148000280000500000a00009400202,1⟩
private def b85 : PackedBoard := ⟨10,0x40400280000500000a2000140000280000500000a00011400202,1⟩
private def b86 : PackedBoard := ⟨10,0x40400280000508000a0000140000280000500000a00021400202,1⟩
private def b87 : PackedBoard := ⟨10,0x40c00280000500000a0000140000280000500000a00081400202,1⟩
private def b88 : PackedBoard := ⟨10,0x40400280000500000a0000140000280000500000b00001400206,0⟩
private def b89 : PackedBoard := ⟨10,0x40400280000500000a0000140000290000500000a00001400212,0⟩
private def b90 : PackedBoard := ⟨10,0x40400280000500000a0000144000280000500000a00001400222,0⟩
private def b91 : PackedBoard := ⟨10,0x40400280000500000a1000140000280000500000a00001400242,0⟩
private def b92 : PackedBoard := ⟨10,0x40400281000500000a0000140000280000500000a00001400302,0⟩

private theorem x4 : Excluded 10 b4 := by
  exact mixed_short_row 10 b4 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel)

private theorem x5 : Excluded 10 b5 := by
  apply mixed_mark_step 10 b5 ⟨3,by decide⟩ [[9,8,7,6,4,5,1,0,2]] (by decide +kernel)
  apply mixed_edge_step 10 (b5.confirmTwo 3) (by decide) ⟨9,by decide⟩ ⟨5,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 10 ((b5.confirmTwo 3).addOld 9 5) ⟨7,by decide⟩ [[0,1,2,3,4,6,5,9,8]] (by decide +kernel)

private theorem x6 : Excluded 10 b6 := by
  apply mixed_mark_step 10 b6 ⟨3,by decide⟩ [[2,0,1,5,6,7,8,9,4]] (by decide +kernel)
  apply mixed_mark_step 10 (b6.confirmTwo 3) ⟨7,by decide⟩ [[8,9,4,3,2,0,1,5,6]] (by decide +kernel)
  apply mixed_mark_step 10 ((b6.confirmTwo 3).confirmTwo 7) ⟨8,by decide⟩ [[9,4,3,2,0,1,5,6,7]] (by decide +kernel)
  exact many_marks 10 (((b6.confirmTwo 3).confirmTwo 7).confirmTwo 8) (by decide +kernel)

private theorem x3 : Excluded 10 b3 := by
  apply split 10 b3 ⟨4,by decide⟩ [[9,8,7,6,5,1,0,2,3,4]] (by decide +kernel) [b4,b5,b6] (by decide +kernel)
  exact ⟨x4,⟨x5,⟨x6,True.intro⟩⟩⟩

private theorem x8 : Excluded 10 b8 := by
  apply mixed_mark_step 10 b8 ⟨3,by decide⟩ [[2,0,1,6,7,8,9,5,4]] (by decide +kernel)
  apply mixed_mark_step 10 (b8.confirmTwo 3) ⟨7,by decide⟩ [[6,1,0,2,3,4,5,9,8]] (by decide +kernel)
  apply mixed_mark_step 10 ((b8.confirmTwo 3).confirmTwo 7) ⟨8,by decide⟩ [[9,5,4,3,2,0,1,6,7]] (by decide +kernel)
  apply mixed_mark_step 10 (((b8.confirmTwo 3).confirmTwo 7).confirmTwo 8) ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel)
  exact many_marks 10 ((((b8.confirmTwo 3).confirmTwo 7).confirmTwo 8).confirmTwo 9) (by decide +kernel)

private theorem x9 : Excluded 10 b9 := by
  apply mixed_mark_step 10 b9 ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7,9]] (by decide +kernel)
  apply mixed_mark_step 10 (b9.confirmTwo 8) ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel)
  exact many_marks 10 ((b9.confirmTwo 8).confirmTwo 9) (by decide +kernel)

private theorem x7 : Excluded 10 b7 := by
  apply split 10 b7 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) [b8,b9] (by decide +kernel)
  exact ⟨x8,⟨x9,True.intro⟩⟩

private theorem x10 : Excluded 10 b10 := by
  apply mixed_mark_step 10 b10 ⟨6,by decide⟩ [[7,8,9,1,0,2,3,4,5]] (by decide +kernel)
  apply mixed_edge_step 10 (b10.confirmTwo 6) (by decide) ⟨5,by decide⟩ ⟨9,by decide⟩ [[4,3,2,0,1,9,8,7,6]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 10 ((b10.confirmTwo 6).addOld 5 9) ⟨3,by decide⟩ [[2,0,1,9,8,7,6,5,4]] (by decide +kernel)

private theorem x2 : Excluded 10 b2 := by
  apply split 10 b2 ⟨1,by decide⟩ [[9,8,7,6,5,4,3,2,0,1]] (by decide +kernel) [b3,b7,b10] (by decide +kernel)
  exact ⟨x3,⟨x7,⟨x10,True.intro⟩⟩⟩

private theorem x12 : Excluded 10 b12 := by
  exact copy 10 b4 b12 0x128398a418801 (by decide +kernel) x4

private theorem x13 : Excluded 10 b13 := by
  exact copy 10 b5 b13 0x128398a418801 (by decide +kernel) x5

private theorem x14 : Excluded 10 b14 := by
  exact copy 10 b6 b14 0x128398a418801 (by decide +kernel) x6

private theorem x11 : Excluded 10 b11 := by
  apply mixed_mark_step 10 b11 ⟨1,by decide⟩ [[9,8,7,6,5,4,3,2,0]] (by decide +kernel)
  apply split 10 (b11.confirmTwo 1) ⟨4,by decide⟩ [[9,8,7,6,5,0,1,2,3,4]] (by decide +kernel) [b12,b13,b14] (by decide +kernel)
  exact ⟨x12,⟨x13,⟨x14,True.intro⟩⟩⟩

private theorem x16 : Excluded 10 b16 := by
  exact copy 10 b7 b16 0x128398a418801 (by decide +kernel) x7

private theorem x17 : Excluded 10 b17 := by
  apply mixed_mark_step 10 b17 ⟨4,by decide⟩ [[3,2,0,1,9,8,7,6,5]] (by decide +kernel)
  apply mixed_mark_step 10 (b17.confirmTwo 4) ⟨8,by decide⟩ [[9,1,0,2,3,4,5,6,7]] (by decide +kernel)
  apply mixed_edge_step 10 ((b17.confirmTwo 4).confirmTwo 8) (by decide) ⟨3,by decide⟩ ⟨7,by decide⟩ [[2,0,1,9,8,7,6,5,4]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 10 (((b17.confirmTwo 4).confirmTwo 8).addOld 3 7) ⟨5,by decide⟩ [[9,8,7,6,0,1,2,3,4]] (by decide +kernel)

private theorem x15 : Excluded 10 b15 := by
  apply split 10 b15 ⟨1,by decide⟩ [[9,8,7,6,5,4,3,2,0,1]] (by decide +kernel) [b16,b17] (by decide +kernel)
  exact ⟨x16,⟨x17,True.intro⟩⟩

private theorem x19 : Excluded 10 b19 := by
  exact copy 10 b10 b19 0x128398a418801 (by decide +kernel) x10

private theorem x20 : Excluded 10 b20 := by
  exact copy 10 b17 b20 0x128398a418801 (by decide +kernel) x17

private theorem x18 : Excluded 10 b18 := by
  apply split 10 b18 ⟨1,by decide⟩ [[0,9,8,7,6,5,4,3,2,1]] (by decide +kernel) [b19,b20] (by decide +kernel)
  exact ⟨x19,⟨x20,True.intro⟩⟩

private theorem x1 : Excluded 10 b1 := by
  apply split 10 b1 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b2,b11,b15,b18] (by decide +kernel)
  exact ⟨x2,⟨x11,⟨x15,⟨x18,True.intro⟩⟩⟩⟩

private theorem x23 : Excluded 10 b23 := by
  apply mixed_edge_step 10 b23 (by decide) ⟨1,by decide⟩ ⟨7,by decide⟩ [[0,4,5,6,7,8,9,3,2]] (by decide +kernel) (by decide +kernel)
  apply mixed_mark_step 10 (b23.addOld 1 7) ⟨2,by decide⟩ [[3,9,8,7,6,5,4,0,1]] (by decide +kernel)
  apply mixed_mark_step 10 ((b23.addOld 1 7).confirmTwo 2) ⟨6,by decide⟩ [[5,4,0,1,2,3,9,8,7]] (by decide +kernel)
  exact many_marks 10 (((b23.addOld 1 7).confirmTwo 2).confirmTwo 6) (by decide +kernel)

private theorem x24 : Excluded 10 b24 := by
  apply mixed_mark_step 10 b24 ⟨6,by decide⟩ [[0,1,2,3,4,5,9,8,7]] (by decide +kernel)
  apply mixed_mark_step 10 (b24.confirmTwo 6) ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel)
  exact many_marks 10 ((b24.confirmTwo 6).confirmTwo 9) (by decide +kernel)

private theorem x25 : Excluded 10 b25 := by
  exact copy 10 b1 b25 0x110c8531d09 (by decide +kernel) x1

private theorem x22 : Excluded 10 b22 := by
  apply split 10 b22 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) [b23,b24,b25] (by decide +kernel)
  exact ⟨x23,⟨x24,⟨x25,True.intro⟩⟩⟩

private theorem x26 : Excluded 10 b26 := by
  apply mixed_mark_step 10 b26 ⟨1,by decide⟩ [[9,8,7,6,5,0,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 10 (b26.confirmTwo 1) ⟨3,by decide⟩ [[9,8,7,6,5,4,0,1,2]] (by decide +kernel)
  apply mixed_edge_step 10 ((b26.confirmTwo 1).confirmTwo 3) (by decide) ⟨9,by decide⟩ ⟨5,by decide⟩ [[0,1,2,3,4,5,6,7,8]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 10 (((b26.confirmTwo 1).confirmTwo 3).addOld 9 5) ⟨6,by decide⟩ [[0,1,2,3,4,5,9,8,7]] (by decide +kernel)

private theorem x28 : Excluded 10 b28 := by
  exact copy 10 b22 b28 0x128398a400443 (by decide +kernel) x22

private theorem x29 : Excluded 10 b29 := by
  apply mixed_mark_step 10 b29 ⟨1,by decide⟩ [[0,4,5,6,7,8,9,3,2]] (by decide +kernel)
  apply mixed_mark_step 10 (b29.confirmTwo 1) ⟨2,by decide⟩ [[7,6,5,4,3,9,8,0,1]] (by decide +kernel)
  apply mixed_mark_step 10 ((b29.confirmTwo 1).confirmTwo 2) ⟨5,by decide⟩ [[4,0,1,2,3,9,8,7,6]] (by decide +kernel)
  apply mixed_mark_step 10 (((b29.confirmTwo 1).confirmTwo 2).confirmTwo 5) ⟨6,by decide⟩ [[5,4,0,1,2,3,9,8,7]] (by decide +kernel)
  exact many_marks 10 ((((b29.confirmTwo 1).confirmTwo 2).confirmTwo 5).confirmTwo 6) (by decide +kernel)

private theorem x27 : Excluded 10 b27 := by
  apply split 10 b27 ⟨3,by decide⟩ [[9,8,7,6,5,4,0,1,2,3]] (by decide +kernel) [b28,b29] (by decide +kernel)
  exact ⟨x28,⟨x29,True.intro⟩⟩

private theorem x31 : Excluded 10 b31 := by
  exact copy 10 b23 b31 0xa63a12020c41 (by decide +kernel) x23

private theorem x32 : Excluded 10 b32 := by
  exact copy 10 b29 b32 0xa63a12020c41 (by decide +kernel) x29

private theorem x30 : Excluded 10 b30 := by
  apply split 10 b30 ⟨1,by decide⟩ [[0,9,8,7,6,5,4,3,2,1]] (by decide +kernel) [b31,b32] (by decide +kernel)
  exact ⟨x31,⟨x32,True.intro⟩⟩

private theorem x21 : Excluded 10 b21 := by
  apply split 10 b21 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b22,b26,b27,b30] (by decide +kernel)
  exact ⟨x22,⟨x26,⟨x27,⟨x30,True.intro⟩⟩⟩⟩

private theorem x36 : Excluded 10 b36 := by
  apply mixed_edge_step 10 b36 (by decide) ⟨2,by decide⟩ ⟨7,by decide⟩ [[0,1,9,8,7,6,5,4,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 10 (b36.addOld 2 7) ⟨4,by decide⟩ [[9,8,7,6,5,0,1,2,3]] (by decide +kernel)

private theorem x37 : Excluded 10 b37 := by
  exact copy 10 b21 b37 0x14a0e629062 (by decide +kernel) x21

private theorem x35 : Excluded 10 b35 := by
  apply split 10 b35 ⟨6,by decide⟩ [[2,3,4,5,0,1,9,8,7,6]] (by decide +kernel) [b36,b37] (by decide +kernel)
  exact ⟨x36,⟨x37,True.intro⟩⟩

private theorem x39 : Excluded 10 b39 := by
  apply mixed_edge_step 10 b39 (by decide) ⟨4,by decide⟩ ⟨6,by decide⟩ [[0,1,2,3,9,8,7,6,5]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 10 (b39.addOld 4 6) ⟨1,by decide⟩ [[0,5,4,6,7,8,9,3,2]] (by decide +kernel)

private theorem x40 : Excluded 10 b40 := by
  exact copy 10 b1 b40 0x1073140110c89 (by decide +kernel) x1

private theorem x38 : Excluded 10 b38 := by
  apply split 10 b38 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) [b39,b40] (by decide +kernel)
  exact ⟨x39,⟨x40,True.intro⟩⟩

private theorem x42 : Excluded 10 b42 := by
  exact copy 10 b1 b42 0x531d0920c41 (by decide +kernel) x1

private theorem x43 : Excluded 10 b43 := by
  exact copy 10 b21 b43 0x10920c41398a0 (by decide +kernel) x21

private theorem x44 : Excluded 10 b44 := by
  exact copy 10 b35 b44 0x128398a418820 (by decide +kernel) x35

private theorem x41 : Excluded 10 b41 := by
  apply split 10 b41 ⟨1,by decide⟩ [[0,5,6,7,8,9,4,3,2,1]] (by decide +kernel) [b42,b43,b44] (by decide +kernel)
  exact ⟨x42,⟨x43,⟨x44,True.intro⟩⟩⟩

private theorem x45 : Excluded 10 b45 := by
  exact copy 10 b1 b45 0x110c8531d09 (by decide +kernel) x1

private theorem x34 : Excluded 10 b34 := by
  apply split 10 b34 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) [b35,b38,b41,b45] (by decide +kernel)
  exact ⟨x35,⟨x38,⟨x41,⟨x45,True.intro⟩⟩⟩⟩

private theorem x46 : Excluded 10 b46 := by
  exact copy 10 b11 b46 0x128398a418820 (by decide +kernel) x11

private theorem x47 : Excluded 10 b47 := by
  exact copy 10 b26 b47 0x128398a418820 (by decide +kernel) x26

private theorem x49 : Excluded 10 b49 := by
  exact copy 10 b34 b49 0x1283980520c41 (by decide +kernel) x34

private theorem x50 : Excluded 10 b50 := by
  exact copy 10 b1 b50 0x1283980520c41 (by decide +kernel) x1

private theorem x51 : Excluded 10 b51 := by
  exact copy 10 b1 b51 0x831052839805 (by decide +kernel) x1

private theorem x48 : Excluded 10 b48 := by
  apply split 10 b48 ⟨1,by decide⟩ [[9,8,7,6,0,5,4,3,2,1]] (by decide +kernel) [b49,b50,b51] (by decide +kernel)
  exact ⟨x49,⟨x50,⟨x51,True.intro⟩⟩⟩

private theorem x53 : Excluded 10 b53 := by
  exact copy 10 b34 b53 0x128398a008864 (by decide +kernel) x34

private theorem x54 : Excluded 10 b54 := by
  exact copy 10 b21 b54 0x128398a418820 (by decide +kernel) x21

private theorem x55 : Excluded 10 b55 := by
  exact copy 10 b29 b55 0x1241882041cc5 (by decide +kernel) x29

private theorem x52 : Excluded 10 b52 := by
  apply split 10 b52 ⟨4,by decide⟩ [[9,8,7,6,5,0,1,2,3,4]] (by decide +kernel) [b53,b54,b55] (by decide +kernel)
  exact ⟨x53,⟨x54,⟨x55,True.intro⟩⟩⟩

private theorem x57 : Excluded 10 b57 := by
  exact copy 10 b41 b57 0xc74240520c41 (by decide +kernel) x41

private theorem x58 : Excluded 10 b58 := by
  exact copy 10 b1 b58 0x941cc520c41 (by decide +kernel) x1

private theorem x59 : Excluded 10 b59 := by
  exact copy 10 b21 b59 0x941cc520c41 (by decide +kernel) x21

private theorem x60 : Excluded 10 b60 := by
  exact copy 10 b29 b60 0xc520c413a120 (by decide +kernel) x29

private theorem x61 : Excluded 10 b61 := by
  exact copy 10 b1 b61 0x43214c742420 (by decide +kernel) x1

private theorem x56 : Excluded 10 b56 := by
  apply split 10 b56 ⟨1,by decide⟩ [[0,9,8,7,6,5,4,3,2,1]] (by decide +kernel) [b57,b58,b59,b60,b61] (by decide +kernel)
  exact ⟨x57,⟨x58,⟨x59,⟨x60,⟨x61,True.intro⟩⟩⟩⟩⟩

private theorem x33 : Excluded 10 b33 := by
  apply split 10 b33 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b34,b46,b47,b48,b52,b56] (by decide +kernel)
  exact ⟨x34,⟨x46,⟨x47,⟨x48,⟨x52,⟨x56,True.intro⟩⟩⟩⟩⟩⟩

private theorem x65 : Excluded 10 b65 := by
  exact copy 10 b36 b65 0x43214c742420 (by decide +kernel) x36

private theorem x66 : Excluded 10 b66 := by
  exact copy 10 b36 b66 0x62080c742485 (by decide +kernel) x36

private theorem x67 : Excluded 10 b67 := by
  exact copy 10 b1 b67 0x110c8531d09 (by decide +kernel) x1

private theorem x64 : Excluded 10 b64 := by
  apply split 10 b64 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) [b65,b66,b67] (by decide +kernel)
  exact ⟨x65,⟨x66,⟨x67,True.intro⟩⟩⟩

private theorem x68 : Excluded 10 b68 := by
  exact copy 10 b1 b68 0x1283980110c85 (by decide +kernel) x1

private theorem x69 : Excluded 10 b69 := by
  exact copy 10 b21 b69 0x110c8531d09 (by decide +kernel) x21

private theorem x63 : Excluded 10 b63 := by
  apply split 10 b63 ⟨5,by decide⟩ [[9,8,7,6,0,1,2,3,4,5]] (by decide +kernel) [b64,b68,b69] (by decide +kernel)
  exact ⟨x64,⟨x68,⟨x69,True.intro⟩⟩⟩

private theorem x70 : Excluded 10 b70 := by
  exact copy 10 b15 b70 0x128398a418820 (by decide +kernel) x15

private theorem x71 : Excluded 10 b71 := by
  exact copy 10 b48 b71 0x128398a418820 (by decide +kernel) x48

private theorem x72 : Excluded 10 b72 := by
  exact copy 10 b21 b72 0x22190a63a120 (by decide +kernel) x21

private theorem x62 : Excluded 10 b62 := by
  apply split 10 b62 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b63,b70,b71,b72] (by decide +kernel)
  exact ⟨x63,⟨x70,⟨x71,⟨x72,True.intro⟩⟩⟩⟩

private theorem x75 : Excluded 10 b75 := by
  exact copy 10 b38 b75 0x8531d0918820 (by decide +kernel) x38

private theorem x76 : Excluded 10 b76 := by
  exact copy 10 b33 b76 0x110c8531d09 (by decide +kernel) x33

private theorem x77 : Excluded 10 b77 := by
  exact copy 10 b1 b77 0x110c8531d09 (by decide +kernel) x1

private theorem x74 : Excluded 10 b74 := by
  apply split 10 b74 ⟨9,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) [b75,b76,b77] (by decide +kernel)
  exact ⟨x75,⟨x76,⟨x77,True.intro⟩⟩⟩

private theorem x78 : Excluded 10 b78 := by
  exact copy 10 b27 b78 0x128398a418820 (by decide +kernel) x27

private theorem x79 : Excluded 10 b79 := by
  exact copy 10 b52 b79 0x128398a418820 (by decide +kernel) x52

private theorem x80 : Excluded 10 b80 := by
  exact copy 10 b1 b80 0x22190a63a120 (by decide +kernel) x1

private theorem x73 : Excluded 10 b73 := by
  apply split 10 b73 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b74,b78,b79,b80] (by decide +kernel)
  exact ⟨x74,⟨x78,⟨x79,⟨x80,True.intro⟩⟩⟩⟩

private theorem x83 : Excluded 10 b83 := by
  exact copy 10 b1 b83 0x941cc520c41 (by decide +kernel) x1

private theorem x84 : Excluded 10 b84 := by
  exact copy 10 b21 b84 0x941cc520c41 (by decide +kernel) x21

private theorem x85 : Excluded 10 b85 := by
  exact copy 10 b41 b85 0xa4188263a120 (by decide +kernel) x41

private theorem x86 : Excluded 10 b86 := by
  exact copy 10 b23 b86 0xc520c413a120 (by decide +kernel) x23

private theorem x87 : Excluded 10 b87 := by
  exact copy 10 b73 b87 0x110c8531d09 (by decide +kernel) x73

private theorem x82 : Excluded 10 b82 := by
  apply split 10 b82 ⟨1,by decide⟩ [[0,9,8,7,6,5,4,3,2,1]] (by decide +kernel) [b83,b84,b85,b86,b87] (by decide +kernel)
  exact ⟨x83,⟨x84,⟨x85,⟨x86,⟨x87,True.intro⟩⟩⟩⟩⟩

private theorem x88 : Excluded 10 b88 := by
  exact copy 10 b18 b88 0x128398a418820 (by decide +kernel) x18

private theorem x89 : Excluded 10 b89 := by
  exact copy 10 b30 b89 0x128398a418820 (by decide +kernel) x30

private theorem x90 : Excluded 10 b90 := by
  exact copy 10 b56 b90 0x128398a418820 (by decide +kernel) x56

private theorem x91 : Excluded 10 b91 := by
  exact copy 10 b62 b91 0x128398a418820 (by decide +kernel) x62

private theorem x92 : Excluded 10 b92 := by
  exact copy 10 b73 b92 0x128398a418820 (by decide +kernel) x73

private theorem x81 : Excluded 10 b81 := by
  apply split 10 b81 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b82,b88,b89,b90,b91,b92] (by decide +kernel)
  exact ⟨x82,⟨x88,⟨x89,⟨x90,⟨x91,⟨x92,True.intro⟩⟩⟩⟩⟩⟩

private theorem x0 : Excluded 10 b0 := by
  apply split 10 b0 ⟨0,by decide⟩ [[9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b1,b21,b33,b62,b73,b81] (by decide +kernel)
  exact ⟨x1,⟨x21,⟨x33,⟨x62,⟨x73,⟨x81,True.intro⟩⟩⟩⟩⟩⟩

theorem root_excluded : Excluded 10 (PackedBoard.pack (pathDiagram 10)) := by
  change Excluded 10 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed10

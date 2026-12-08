import MixedCapacity

namespace W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed11
open W402.LongestPath.Fixed.LocalCertificate

private def b0 : PackedBoard := ⟨11,0x20000140000280000500000a0000140000280000500000a00001400002,0⟩
private def b1 : PackedBoard := ⟨11,0x20000140000280000500000a0000140000280000500000b00001400006,0⟩
private def b2 : PackedBoard := ⟨11,0x20000140000280000500000a0000140000280000500000b00001400006,1⟩
private def b3 : PackedBoard := ⟨11,0x20000140000280000500000a0000148000280000500000b00009400006,1⟩
private def b4 : PackedBoard := ⟨11,0x20000140000280000500000a0000148000280000500000b00009400006,17⟩
private def b5 : PackedBoard := ⟨11,0x20000140000280000500000b0000148000680000500000b00009400006,1⟩
private def b6 : PackedBoard := ⟨11,0x22000140000280000500000b0001148000680000500000b00009400006,9⟩
private def b7 : PackedBoard := ⟨11,0x24000140000280000500004b0000148000680000500000b00009400006,9⟩
private def b8 : PackedBoard := ⟨11,0x30000140000680000500000b0000148000680000500000b00009400006,9⟩
private def b9 : PackedBoard := ⟨11,0x20000144000280000500000a0000148002280000500000b00009400006,1⟩
private def b10 : PackedBoard := ⟨11,0x20000144000280000500000a0000148002280000500000b00009400006,257⟩
private def b11 : PackedBoard := ⟨11,0x30000144000680000500000a0000148002280000500000b00009400006,1⟩
private def b12 : PackedBoard := ⟨11,0x21000140000280000500000a0000148004280000500000b00009400006,1⟩
private def b13 : PackedBoard := ⟨11,0x21000140000280000500000a0000148004280000500000b00009400006,9⟩
private def b14 : PackedBoard := ⟨11,0x21000140000280000520000a0000148004280002500000b00009400006,1⟩
private def b15 : PackedBoard := ⟨11,0x20000140000280000500000a2000140000280000500000b00011400006,1⟩
private def b16 : PackedBoard := ⟨11,0x20000140000280000500000a2000140000280000500000b00011400006,33⟩
private def b17 : PackedBoard := ⟨11,0x20000140000280000500000a2000160000280000d00000b00011400006,1⟩
private def b18 : PackedBoard := ⟨11,0x20000148000280000500000a2000940000280000500000b00011400006,1⟩
private def b19 : PackedBoard := ⟨11,0x20000148000280000500000a2000940000280000500000b00011400006,257⟩
private def b20 : PackedBoard := ⟨11,0x30000148000680000500000a2000940000280000500000b00011400006,1⟩
private def b21 : PackedBoard := ⟨11,0x22000140000280000500000a2001140000280000500000b00011400006,1⟩
private def b22 : PackedBoard := ⟨11,0x22000140000280000500000a2001140000280000500000b00011400006,17⟩
private def b23 : PackedBoard := ⟨11,0x22000140000280000500000b2001140000680000500000b00011400006,1⟩
private def b24 : PackedBoard := ⟨11,0x20000140800280000500000a0000140000280000500000b00081400006,1⟩
private def b25 : PackedBoard := ⟨11,0x21000140800280000500000a0000140004280000500000b00081400006,1⟩
private def b26 : PackedBoard := ⟨11,0x30000140800680000500000a0000140000280000500000b00081400006,1⟩
private def b27 : PackedBoard := ⟨11,0x20200140000280000500000a0000140000280000500000b00101400006,1⟩
private def b28 : PackedBoard := ⟨11,0x20200140000280000500000a0000140000280000500000b00101400006,65⟩
private def b29 : PackedBoard := ⟨11,0x20200144000280000500000a0000140002280000500000b00101400006,65⟩
private def b30 : PackedBoard := ⟨11,0x21200140000280000500000a0000140004280000500000b00101400006,65⟩
private def b31 : PackedBoard := ⟨11,0x20200140000280000500000b0000140000680000500000b00101400006,1⟩
private def b32 : PackedBoard := ⟨11,0x202001400002c0000500001a0000140000280000500000b00101400006,1⟩
private def b33 : PackedBoard := ⟨11,0x20000140000280000500000a0000144000280000500000b00001400026,0⟩
private def b34 : PackedBoard := ⟨11,0x20000140000280000500000a0000144000280000500000b00001400026,18⟩
private def b35 : PackedBoard := ⟨11,0x20000140000280000500000b0000144000680000500000b00001400026,2⟩
private def b36 : PackedBoard := ⟨11,0x20000144000280000500000a0000144002280000500000b00001400026,2⟩
private def b37 : PackedBoard := ⟨11,0x21000140000280000500000a0000144004280000500000b00001400026,2⟩
private def b38 : PackedBoard := ⟨11,0x20000140000280000500000a1000140000280000500000b00001400046,0⟩
private def b39 : PackedBoard := ⟨11,0x20000140000280000500000a1000140000280000500000b00001400046,2⟩
private def b40 : PackedBoard := ⟨11,0x20000140800280000500000a1000140000280000500000b00081400046,0⟩
private def b41 : PackedBoard := ⟨11,0x20000140400280000500000a0000140000280000500000b00001400206,0⟩
private def b42 : PackedBoard := ⟨11,0x20000140400280000500000a0000140000280000500000b00001400206,2⟩
private def b43 : PackedBoard := ⟨11,0x20000140400280000500000a2000140000280000500000b00011400206,0⟩
private def b44 : PackedBoard := ⟨11,0x20100140000280000500000a0000140000280000500000b00001400406,0⟩
private def b45 : PackedBoard := ⟨11,0x20100140000280000500000a0000140000280000500000b00001400406,66⟩
private def b46 : PackedBoard := ⟨11,0x20100140000280000500000b0000140000680000500000b00001400406,2⟩
private def b47 : PackedBoard := ⟨11,0x201001400002c0000500001a0000140000280000500000b00001400406,2⟩
private def b48 : PackedBoard := ⟨11,0x20000140000280000500000a0000140000290000500000a00001400012,0⟩
private def b49 : PackedBoard := ⟨11,0x20000140000280000500000a0000140000290000500000a00001400012,1⟩
private def b50 : PackedBoard := ⟨11,0x20000140000280000500000a0000140000290000500000a00001400012,9⟩
private def b51 : PackedBoard := ⟨11,0x20200140000280000500000a0000140000290000500000a00101400012,9⟩
private def b52 : PackedBoard := ⟨11,0x20200148000280000500000a0000940000290000500000a00101400012,9⟩
private def b53 : PackedBoard := ⟨11,0x22200140000280000500000a0001140000290000500000a00101400012,9⟩
private def b54 : PackedBoard := ⟨11,0x20400140000280000500000a0000140000290000500040a00001400012,9⟩
private def b55 : PackedBoard := ⟨11,0x22000140000280000500000a0001140000290000500000a00001400012,9⟩
private def b56 : PackedBoard := ⟨11,0x22000140000280000500000a2001140000290000500000a00011400012,9⟩
private def b57 : PackedBoard := ⟨11,0x22000140000280000500000a4001140000290000500004a00001400012,9⟩
private def b58 : PackedBoard := ⟨11,0x220001400002c0000500001a0001140000290000500000a00001400012,9⟩
private def b59 : PackedBoard := ⟨11,0x26000140000280000500004a0001140000290000500000a00001400012,9⟩
private def b60 : PackedBoard := ⟨11,0x24000140000280000500004a0000140000290000500000a00001400012,9⟩
private def b61 : PackedBoard := ⟨11,0x24000140000280000508004a0000140000290000500000a00021400012,9⟩
private def b62 : PackedBoard := ⟨11,0x24000140000280000510004a0000140000290000500008a00001400012,9⟩
private def b63 : PackedBoard := ⟨11,0x24000140000280000580004a0000340000290000500000a00001400012,9⟩
private def b64 : PackedBoard := ⟨11,0x30000140000680000500000a0000140000290000500000a00001400012,9⟩
private def b65 : PackedBoard := ⟨11,0x20000140000280000500000a0000160000290000d00000a00001400012,1⟩
private def b66 : PackedBoard := ⟨11,0x20200140000280000500000a0000160000290000d00000a00101400012,5⟩
private def b67 : PackedBoard := ⟨11,0x22000140000280000500000a0001160000290000d00000a00001400012,5⟩
private def b68 : PackedBoard := ⟨11,0x22000140000280000500000a2001160000290000d00000a00011400012,5⟩
private def b69 : PackedBoard := ⟨11,0x220001400002c0000500001a0001160000290000d00000a00001400012,5⟩
private def b70 : PackedBoard := ⟨11,0x26000140000280000500004a0001160000290000d00000a00001400012,5⟩
private def b71 : PackedBoard := ⟨11,0x24000140000280000500004a0000160000290000d00000a00001400012,5⟩
private def b72 : PackedBoard := ⟨11,0x24000140000280000508004a0000160000290000d00000a00021400012,5⟩
private def b73 : PackedBoard := ⟨11,0x24000140000280000580004a0000360000290000d00000a00001400012,5⟩
private def b74 : PackedBoard := ⟨11,0x30000140000680000500000a0000160000290000d00000a00001400012,5⟩
private def b75 : PackedBoard := ⟨11,0x20000140000288000500000a0000140000290004500000a00001400012,1⟩
private def b76 : PackedBoard := ⟨11,0x20000140000288000500000a0000140000290004500000a00001400012,129⟩
private def b77 : PackedBoard := ⟨11,0x20200140000288000500000a0000140000290004500000a00101400012,129⟩
private def b78 : PackedBoard := ⟨11,0x22000140000288000500000a0001140000290004500000a00001400012,129⟩
private def b79 : PackedBoard := ⟨11,0x24000140000288000500004a0000140000290004500000a00001400012,129⟩
private def b80 : PackedBoard := ⟨11,0x20000140000288000508000a0000140000290004500000a00021400012,1⟩
private def b81 : PackedBoard := ⟨11,0x20000160000288000d00000a0000140000290004500000a00001400012,1⟩
private def b82 : PackedBoard := ⟨11,0x20000142000280000500000a0000140000290008500000a00001400012,1⟩
private def b83 : PackedBoard := ⟨11,0x20200142000280000500000a0000140000290008500000a00101400012,1⟩
private def b84 : PackedBoard := ⟨11,0x24000142000280000500004a0000140000290008500000a00001400012,1⟩
private def b85 : PackedBoard := ⟨11,0x20000140000280000500000a0000144000290000500000a00001400032,0⟩
private def b86 : PackedBoard := ⟨11,0x20400140000280000500000a0000144000290000500040a00001400032,10⟩
private def b87 : PackedBoard := ⟨11,0x22000140000280000500000a0001144000290000500000a00001400032,10⟩
private def b88 : PackedBoard := ⟨11,0x24000140000280000500004a0000144000290000500000a00001400032,10⟩
private def b89 : PackedBoard := ⟨11,0x30000140000680000500000a0000144000290000500000a00001400032,10⟩
private def b90 : PackedBoard := ⟨11,0x20000140000281000500000a0000140000290000500000a00001400112,0⟩
private def b91 : PackedBoard := ⟨11,0x20000140000281000500000a0000140000290000500000a00001400112,8⟩
private def b92 : PackedBoard := ⟨11,0x20000142000281000500000a0000140000290008500000a00001400112,0⟩
private def b93 : PackedBoard := ⟨11,0x20000140400280000500000a0000140000290000500000a00001400212,0⟩
private def b94 : PackedBoard := ⟨11,0x20000140400280000500000a0000140000290000500000a00001400212,8⟩
private def b95 : PackedBoard := ⟨11,0x20000140400288000500000a0000140000290004500000a00001400212,0⟩
private def b96 : PackedBoard := ⟨11,0x20000140000280000500000a0000144000280000500000a00001400022,0⟩
private def b97 : PackedBoard := ⟨11,0x20100140000280000500000a0000144000280000500000a00001400422,0⟩
private def b98 : PackedBoard := ⟨11,0x20100140000280000500000a0000144000280000500000a00001400422,2⟩
private def b99 : PackedBoard := ⟨11,0x20100140000280000500000a00001440002c0000500001a00001400422,2⟩
private def b100 : PackedBoard := ⟨11,0x20100140000280000510000a0000144000280000500008a00001400422,2⟩
private def b101 : PackedBoard := ⟨11,0x20100140000280000500000a0000144000280000580000a00003400422,0⟩
private def b102 : PackedBoard := ⟨11,0x20100140000280000508000a0000144000280000500000a00021400422,0⟩
private def b103 : PackedBoard := ⟨11,0x20100140000280000508000a0000144000280000500000a00021400422,68⟩
private def b104 : PackedBoard := ⟨11,0x20100140000280000508000a00001440002c0000500001a00021400422,64⟩
private def b105 : PackedBoard := ⟨11,0x20400140000280000500000a0000144000280000500040a00001400022,0⟩
private def b106 : PackedBoard := ⟨11,0x20400140000280000500000a0000144000280000500040a00001400022,1⟩
private def b107 : PackedBoard := ⟨11,0x20400140000280000500000a0000144000280000580040a00003400022,1⟩
private def b108 : PackedBoard := ⟨11,0x20400140000280000508000a0000144000280000500040a00021400022,1⟩
private def b109 : PackedBoard := ⟨11,0x20400140000280000500000a0000144000290000500040a00001400032,0⟩
private def b110 : PackedBoard := ⟨11,0x20400140400280000500000a0000144000280000500040a00001400222,0⟩
private def b111 : PackedBoard := ⟨11,0x21000140000280000500000a0000144004280000500000a00001400022,0⟩
private def b112 : PackedBoard := ⟨11,0x22000140000280000500000a0001144000280000500000a00001400022,0⟩
private def b113 : PackedBoard := ⟨11,0x22000140000280000500000a0001144000280000500000b00001400026,0⟩
private def b114 : PackedBoard := ⟨11,0x22000140000280000500000a0001144000290000500000a00001400032,0⟩
private def b115 : PackedBoard := ⟨11,0x22000140000280000500000a1001144000280000500000a00001400062,0⟩
private def b116 : PackedBoard := ⟨11,0x22000140000281000500000a0001144000280000500000a00001400122,0⟩
private def b117 : PackedBoard := ⟨11,0x22100140000280000500000a0001144000280000500000a00001400422,0⟩
private def b118 : PackedBoard := ⟨11,0x24000140000280000500004a0000144000280000500000a00001400022,0⟩
private def b119 : PackedBoard := ⟨11,0x30000140000680000500000a0000144000280000500000a00001400022,0⟩
private def b120 : PackedBoard := ⟨11,0x20000140000280000500000a1000140000280000500000a00001400042,0⟩
private def b121 : PackedBoard := ⟨11,0x20000140000280000500000a1000140000280000500000a00001400042,1⟩
private def b122 : PackedBoard := ⟨11,0x20000140000280000500000a1000140000280000500000a00001400042,33⟩
private def b123 : PackedBoard := ⟨11,0x20200140000280000500000a1000140000280000500000a00101400042,33⟩
private def b124 : PackedBoard := ⟨11,0x21200140000280000500000a1000140004280000500000a00101400042,33⟩
private def b125 : PackedBoard := ⟨11,0x30200140000680000500000a1000140000280000500000a00101400042,33⟩
private def b126 : PackedBoard := ⟨11,0x21000140000280000500000a1000140004280000500000a00001400042,33⟩
private def b127 : PackedBoard := ⟨11,0x30000140000680000500000a1000140000280000500000a00001400042,33⟩
private def b128 : PackedBoard := ⟨11,0x20000140000280000500000a1000160000280000d00000a00001400042,1⟩
private def b129 : PackedBoard := ⟨11,0x20000148000280000500000a1000940000280000500000a00001400042,1⟩
private def b130 : PackedBoard := ⟨11,0x20000148000280000500000a1000940000280000500000a00001400042,257⟩
private def b131 : PackedBoard := ⟨11,0x20000148000284000500000a1000940000280000500010a00001400042,1⟩
private def b132 : PackedBoard := ⟨11,0x30000148000680000500000a1000940000280000500000a00001400042,1⟩
private def b133 : PackedBoard := ⟨11,0x22000140000280000500000a1001140000280000500000a00001400042,1⟩
private def b134 : PackedBoard := ⟨11,0x20000140000280000500000a1000140000280000500000b00001400046,0⟩
private def b135 : PackedBoard := ⟨11,0x20000140000280000500000a1000144000280000500000a00001400062,0⟩
private def b136 : PackedBoard := ⟨11,0x20000140400280000500000a1000140000280000500000a00001400242,0⟩
private def b137 : PackedBoard := ⟨11,0x20000140400280000500000a1000140000280000500000a00001400242,32⟩
private def b138 : PackedBoard := ⟨11,0x20000140400280000500000a1000144000280000500000a00001400262,0⟩
private def b139 : PackedBoard := ⟨11,0x20000140400280000500000a1000160000280000d00000a00001400242,0⟩
private def b140 : PackedBoard := ⟨11,0x20100140000280000500000a1000140000280000500000a00001400442,0⟩
private def b141 : PackedBoard := ⟨11,0x20000140000281000500000a0000140000280000500000a00001400102,0⟩
private def b142 : PackedBoard := ⟨11,0x20000140000281000500000a0000140000280000500000a00001400102,1⟩
private def b143 : PackedBoard := ⟨11,0x20000140000281000500000a0000140000280000500000a00001400102,129⟩
private def b144 : PackedBoard := ⟨11,0x20200140000281000500000a0000140000280000500000a00101400102,129⟩
private def b145 : PackedBoard := ⟨11,0x20400140000281000500000a0000140000280000500040a00001400102,129⟩
private def b146 : PackedBoard := ⟨11,0x22000140000281000500000a0001140000280000500000a00001400102,129⟩
private def b147 : PackedBoard := ⟨11,0x24000140000281000500004a0000140000280000500000a00001400102,129⟩
private def b148 : PackedBoard := ⟨11,0x20000140000281000510000a0000140000280000500008a00001400102,1⟩
private def b149 : PackedBoard := ⟨11,0x20000140000281000520000a0000140000280002500000a00001400102,1⟩
private def b150 : PackedBoard := ⟨11,0x20000160000281000d00000a0000140000280000500000a00001400102,1⟩
private def b151 : PackedBoard := ⟨11,0x20200160000281000d00000a0000140000280000500000a00101400102,1⟩
private def b152 : PackedBoard := ⟨11,0x22000160000281000d00000a0001140000280000500000a00001400102,1⟩
private def b153 : PackedBoard := ⟨11,0x20000140000281000500000a0000140000290000500000a00001400112,0⟩
private def b154 : PackedBoard := ⟨11,0x20000140000281000500000a0000144000280000500000a00001400122,0⟩
private def b155 : PackedBoard := ⟨11,0x20000140400281000500000a0000140000280000500000a00001400302,0⟩
private def b156 : PackedBoard := ⟨11,0x20400140400281000500000a0000140000280000500040a00001400302,0⟩
private def b157 : PackedBoard := ⟨11,0x24000140400281000500004a0000140000280000500000a00001400302,0⟩
private def b158 : PackedBoard := ⟨11,0x20000140400280000500000a0000140000280000500000a00001400202,0⟩
private def b159 : PackedBoard := ⟨11,0x20100140400280000500000a0000140000280000500000a00001400602,0⟩
private def b160 : PackedBoard := ⟨11,0x20400140400280000500000a0000140000280000500040a00001400202,0⟩
private def b161 : PackedBoard := ⟨11,0x21000140400280000500000a0000140004280000500000a00001400202,0⟩
private def b162 : PackedBoard := ⟨11,0x24000140400280000500004a0000140000280000500000a00001400202,0⟩
private def b163 : PackedBoard := ⟨11,0x30000140400680000500000a0000140000280000500000a00001400202,0⟩
private def b164 : PackedBoard := ⟨11,0x20100140000280000500000a0000140000280000500000a00001400402,0⟩
private def b165 : PackedBoard := ⟨11,0x20100140000280000500000a0000140000280000500000a00001400402,1⟩
private def b166 : PackedBoard := ⟨11,0x20100140000280000500000a0000140000280000580000a00003400402,1⟩
private def b167 : PackedBoard := ⟨11,0x20100140000280000500000a2000140000280000500000a00011400402,1⟩
private def b168 : PackedBoard := ⟨11,0x20100140000280000508000a0000140000280000500000a00021400402,1⟩
private def b169 : PackedBoard := ⟨11,0x20300140000280000500000a0000140000280000500000a00101400402,1⟩
private def b170 : PackedBoard := ⟨11,0x20100140000280000500000a0000140000280000500000b00001400406,0⟩
private def b171 : PackedBoard := ⟨11,0x20100140000280000500000a0000144000280000500000a00001400422,0⟩
private def b172 : PackedBoard := ⟨11,0x20100140000280000500000a1000140000280000500000a00001400442,0⟩
private def b173 : PackedBoard := ⟨11,0x20100140400280000500000a0000140000280000500000a00001400602,0⟩

private theorem x4 : Excluded 11 b4 := by
  apply mixed_edge_step 11 b4 (by decide) ⟨10,by decide⟩ ⟨6,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b4.addOld 10 6) ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8]] (by decide +kernel)

private theorem x6 : Excluded 11 b6 := by
  apply mixed_edge_step 11 b6 (by decide) ⟨7,by decide⟩ ⟨9,by decide⟩ [[0,1,2,3,4,6,5,10,9,8]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b6.addOld 7 9) ⟨8,by decide⟩ [[0,1,2,3,4,6,5,10,9,7]] (by decide +kernel)

private theorem x7 : Excluded 11 b7 := by
  exact mixed_short_row 11 b7 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8]] (by decide +kernel)

private theorem x8 : Excluded 11 b8 := by
  apply mixed_edge_step 11 b8 (by decide) ⟨9,by decide⟩ ⟨5,by decide⟩ [[0,1,2,3,4,5,6,7,8,10]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b8.addOld 9 5) ⟨7,by decide⟩ [[0,1,2,3,4,6,5,9,10,8]] (by decide +kernel)

private theorem x5 : Excluded 11 b5 := by
  apply mixed_mark_step 11 b5 ⟨3,by decide⟩ [[10,9,8,7,6,4,5,1,0,2]] (by decide +kernel)
  apply split 11 (b5.confirmTwo 3) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b6,b7,b8] (by decide +kernel)
  exact ⟨x6,⟨x7,⟨x8,True.intro⟩⟩⟩

private theorem x10 : Excluded 11 b10 := by
  exact mixed_short_row 11 b10 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)

private theorem x11 : Excluded 11 b11 := by
  apply mixed_mark_step 11 b11 ⟨3,by decide⟩ [[2,0,1,5,6,7,8,10,9,4]] (by decide +kernel)
  apply mixed_mark_step 11 (b11.confirmTwo 3) ⟨7,by decide⟩ [[8,10,9,4,3,2,0,1,5,6]] (by decide +kernel)
  apply mixed_mark_step 11 ((b11.confirmTwo 3).confirmTwo 7) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 (((b11.confirmTwo 3).confirmTwo 7).confirmTwo 10) (by decide +kernel)

private theorem x9 : Excluded 11 b9 := by
  apply split 11 b9 ⟨8,by decide⟩ [[10,9,4,3,2,0,1,5,6,7,8]] (by decide +kernel) [b10,b11] (by decide +kernel)
  exact ⟨x10,⟨x11,True.intro⟩⟩

private theorem x13 : Excluded 11 b13 := by
  apply mixed_edge_step 11 b13 (by decide) ⟨6,by decide⟩ ⟨8,by decide⟩ [[5,1,0,2,3,4,10,9,8,7]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b13.addOld 6 8) ⟨7,by decide⟩ [[5,1,0,2,3,4,10,9,8,6]] (by decide +kernel)

private theorem x14 : Excluded 11 b14 := by
  apply mixed_mark_step 11 b14 ⟨6,by decide⟩ [[5,1,0,2,3,4,10,9,8,7]] (by decide +kernel)
  apply mixed_mark_step 11 (b14.confirmTwo 6) ⟨8,by decide⟩ [[2,0,1,5,6,7,3,4,10,9]] (by decide +kernel)
  apply mixed_mark_step 11 ((b14.confirmTwo 6).confirmTwo 8) ⟨9,by decide⟩ [[10,4,3,2,0,1,5,6,7,8]] (by decide +kernel)
  apply mixed_mark_step 11 (((b14.confirmTwo 6).confirmTwo 8).confirmTwo 9) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 ((((b14.confirmTwo 6).confirmTwo 8).confirmTwo 9).confirmTwo 10) (by decide +kernel)

private theorem x12 : Excluded 11 b12 := by
  apply split 11 b12 ⟨3,by decide⟩ [[2,0,1,5,6,7,8,9,10,4,3]] (by decide +kernel) [b13,b14] (by decide +kernel)
  exact ⟨x13,⟨x14,True.intro⟩⟩

private theorem x3 : Excluded 11 b3 := by
  apply split 11 b3 ⟨4,by decide⟩ [[10,9,8,7,6,5,1,0,2,3,4]] (by decide +kernel) [b4,b5,b9,b12] (by decide +kernel)
  exact ⟨x4,⟨x5,⟨x9,⟨x12,True.intro⟩⟩⟩⟩

private theorem x16 : Excluded 11 b16 := by
  apply mixed_edge_step 11 b16 (by decide) ⟨10,by decide⟩ ⟨4,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b16.addOld 10 4) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)

private theorem x17 : Excluded 11 b17 := by
  apply mixed_mark_step 11 b17 ⟨4,by decide⟩ [[10,9,8,7,6,1,0,2,3,5]] (by decide +kernel)
  apply mixed_edge_step 11 (b17.confirmTwo 4) (by decide) ⟨10,by decide⟩ ⟨6,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 ((b17.confirmTwo 4).addOld 10 6) ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8]] (by decide +kernel)

private theorem x19 : Excluded 11 b19 := by
  exact mixed_short_row 11 b19 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)

private theorem x20 : Excluded 11 b20 := by
  apply mixed_mark_step 11 b20 ⟨3,by decide⟩ [[2,0,1,6,7,8,10,9,5,4]] (by decide +kernel)
  apply mixed_mark_step 11 (b20.confirmTwo 3) ⟨7,by decide⟩ [[6,1,0,2,3,4,5,9,10,8]] (by decide +kernel)
  apply mixed_mark_step 11 ((b20.confirmTwo 3).confirmTwo 7) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 (((b20.confirmTwo 3).confirmTwo 7).confirmTwo 10) (by decide +kernel)

private theorem x18 : Excluded 11 b18 := by
  apply split 11 b18 ⟨8,by decide⟩ [[10,9,5,4,3,2,0,1,6,7,8]] (by decide +kernel) [b19,b20] (by decide +kernel)
  exact ⟨x19,⟨x20,True.intro⟩⟩

private theorem x22 : Excluded 11 b22 := by
  apply mixed_edge_step 11 b22 (by decide) ⟨3,by decide⟩ ⟨7,by decide⟩ [[2,0,1,6,7,8,9,10,5,4]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b22.addOld 3 7) ⟨8,by decide⟩ [[2,0,1,6,7,3,4,5,10,9]] (by decide +kernel)

private theorem x23 : Excluded 11 b23 := by
  exact copy 11 b12 b23 0x154941cc418820 (by decide +kernel) x12

private theorem x21 : Excluded 11 b21 := by
  apply split 11 b21 ⟨4,by decide⟩ [[5,10,9,8,7,6,1,0,2,3,4]] (by decide +kernel) [b22,b23] (by decide +kernel)
  exact ⟨x22,⟨x23,True.intro⟩⟩

private theorem x15 : Excluded 11 b15 := by
  apply split 11 b15 ⟨5,by decide⟩ [[10,9,8,7,6,1,0,2,3,4,5]] (by decide +kernel) [b16,b17,b18,b21] (by decide +kernel)
  exact ⟨x16,⟨x17,⟨x18,⟨x21,True.intro⟩⟩⟩⟩

private theorem x25 : Excluded 11 b25 := by
  exact copy 11 b15 b25 0x14c74254418820 (by decide +kernel) x15

private theorem x26 : Excluded 11 b26 := by
  apply mixed_mark_step 11 b26 ⟨6,by decide⟩ [[7,8,10,9,1,0,2,3,4,5]] (by decide +kernel)
  apply mixed_mark_step 11 (b26.confirmTwo 6) ⟨7,by decide⟩ [[8,10,9,1,0,2,3,4,5,6]] (by decide +kernel)
  apply mixed_mark_step 11 ((b26.confirmTwo 6).confirmTwo 7) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 (((b26.confirmTwo 6).confirmTwo 7).confirmTwo 10) (by decide +kernel)

private theorem x24 : Excluded 11 b24 := by
  apply split 11 b24 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b25,b26] (by decide +kernel)
  exact ⟨x25,⟨x26,True.intro⟩⟩

private theorem x29 : Excluded 11 b29 := by
  exact mixed_short_row 11 b29 ⟨8,by decide⟩ [[9,10,1,0,2,3,4,5,6,7]] (by decide +kernel)

private theorem x30 : Excluded 11 b30 := by
  exact copy 11 b12 b30 0x14c74254418820 (by decide +kernel) x12

private theorem x28 : Excluded 11 b28 := by
  apply split 11 b28 ⟨4,by decide⟩ [[3,2,0,1,10,9,8,7,6,5,4]] (by decide +kernel) [b29,b30] (by decide +kernel)
  exact ⟨x29,⟨x30,True.intro⟩⟩

private theorem x31 : Excluded 11 b31 := by
  apply mixed_mark_step 11 b31 ⟨5,by decide⟩ [[3,2,0,1,10,9,8,7,6,4]] (by decide +kernel)
  apply mixed_mark_step 11 (b31.confirmTwo 5) ⟨7,by decide⟩ [[8,9,10,1,0,2,3,4,5,6]] (by decide +kernel)
  exact many_marks 11 ((b31.confirmTwo 5).confirmTwo 7) (by decide +kernel)

private theorem x32 : Excluded 11 b32 := by
  apply mixed_mark_step 11 b32 ⟨7,by decide⟩ [[9,10,1,0,2,3,4,5,6,8]] (by decide +kernel)
  apply mixed_edge_step 11 (b32.confirmTwo 7) (by decide) ⟨3,by decide⟩ ⟨9,by decide⟩ [[2,0,1,10,9,8,7,6,5,4]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 ((b32.confirmTwo 7).addOld 3 9) ⟨5,by decide⟩ [[4,3,2,0,1,10,9,8,7,6]] (by decide +kernel)

private theorem x27 : Excluded 11 b27 := by
  apply split 11 b27 ⟨6,by decide⟩ [[7,8,9,10,1,0,2,3,4,5,6]] (by decide +kernel) [b28,b31,b32] (by decide +kernel)
  exact ⟨x28,⟨x31,⟨x32,True.intro⟩⟩⟩

private theorem x2 : Excluded 11 b2 := by
  apply split 11 b2 ⟨1,by decide⟩ [[10,9,8,7,6,5,4,3,2,0,1]] (by decide +kernel) [b3,b15,b24,b27] (by decide +kernel)
  exact ⟨x3,⟨x15,⟨x24,⟨x27,True.intro⟩⟩⟩⟩

private theorem x34 : Excluded 11 b34 := by
  exact copy 11 b4 b34 0x2928398a418801 (by decide +kernel) x4

private theorem x35 : Excluded 11 b35 := by
  exact copy 11 b5 b35 0x2928398a418801 (by decide +kernel) x5

private theorem x36 : Excluded 11 b36 := by
  exact copy 11 b9 b36 0x2928398a418801 (by decide +kernel) x9

private theorem x37 : Excluded 11 b37 := by
  exact copy 11 b12 b37 0x2928398a418801 (by decide +kernel) x12

private theorem x33 : Excluded 11 b33 := by
  apply mixed_mark_step 11 b33 ⟨1,by decide⟩ [[10,9,8,7,6,5,4,3,2,0]] (by decide +kernel)
  apply split 11 (b33.confirmTwo 1) ⟨4,by decide⟩ [[10,9,8,7,6,5,0,1,2,3,4]] (by decide +kernel) [b34,b35,b36,b37] (by decide +kernel)
  exact ⟨x34,⟨x35,⟨x36,⟨x37,True.intro⟩⟩⟩⟩

private theorem x39 : Excluded 11 b39 := by
  exact copy 11 b15 b39 0x2928398a418801 (by decide +kernel) x15

private theorem x40 : Excluded 11 b40 := by
  exact mixed_short_row 11 b40 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)

private theorem x38 : Excluded 11 b38 := by
  apply split 11 b38 ⟨1,by decide⟩ [[10,9,8,7,6,5,4,3,2,0,1]] (by decide +kernel) [b39,b40] (by decide +kernel)
  exact ⟨x39,⟨x40,True.intro⟩⟩

private theorem x42 : Excluded 11 b42 := by
  exact copy 11 b24 b42 0x2928398a418801 (by decide +kernel) x24

private theorem x43 : Excluded 11 b43 := by
  exact copy 11 b40 b43 0x2928398a418801 (by decide +kernel) x40

private theorem x41 : Excluded 11 b41 := by
  apply split 11 b41 ⟨1,by decide⟩ [[10,9,8,7,6,5,4,3,2,0,1]] (by decide +kernel) [b42,b43] (by decide +kernel)
  exact ⟨x42,⟨x43,True.intro⟩⟩

private theorem x45 : Excluded 11 b45 := by
  exact copy 11 b28 b45 0x2928398a418801 (by decide +kernel) x28

private theorem x46 : Excluded 11 b46 := by
  exact copy 11 b31 b46 0x2928398a418801 (by decide +kernel) x31

private theorem x47 : Excluded 11 b47 := by
  exact copy 11 b32 b47 0x2928398a418801 (by decide +kernel) x32

private theorem x44 : Excluded 11 b44 := by
  apply mixed_mark_step 11 b44 ⟨1,by decide⟩ [[0,10,9,8,7,6,5,4,3,2]] (by decide +kernel)
  apply split 11 (b44.confirmTwo 1) ⟨6,by decide⟩ [[7,8,9,10,0,1,2,3,4,5,6]] (by decide +kernel) [b45,b46,b47] (by decide +kernel)
  exact ⟨x45,⟨x46,⟨x47,True.intro⟩⟩⟩

private theorem x1 : Excluded 11 b1 := by
  apply split 11 b1 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b2,b33,b38,b41,b44] (by decide +kernel)
  exact ⟨x2,⟨x33,⟨x38,⟨x41,⟨x44,True.intro⟩⟩⟩⟩⟩

private theorem x52 : Excluded 11 b52 := by
  exact mixed_short_row 11 b52 ⟨8,by decide⟩ [[2,3,4,0,1,10,9,5,6,7]] (by decide +kernel)

private theorem x53 : Excluded 11 b53 := by
  apply mixed_edge_step 11 b53 (by decide) ⟨2,by decide⟩ ⟨10,by decide⟩ [[0,1,10,9,8,7,6,5,4,3]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b53.addOld 2 10) ⟨9,by decide⟩ [[0,1,10,2,3,4,5,6,7,8]] (by decide +kernel)

private theorem x51 : Excluded 11 b51 := by
  apply split 11 b51 ⟨5,by decide⟩ [[2,3,4,0,1,10,9,8,7,6,5]] (by decide +kernel) [b52,b53] (by decide +kernel)
  exact ⟨x52,⟨x53,True.intro⟩⟩

private theorem x54 : Excluded 11 b54 := by
  exact copy 11 b51 b54 0x2928398a400443 (by decide +kernel) x51

private theorem x56 : Excluded 11 b56 := by
  exact copy 11 b53 b56 0x18e84a8a418820 (by decide +kernel) x53

private theorem x57 : Excluded 11 b57 := by
  exact copy 11 b53 b57 0x18e84a8a400443 (by decide +kernel) x53

private theorem x58 : Excluded 11 b58 := by
  exact copy 11 b1 b58 0x22190aa4a0e6 (by decide +kernel) x1

private theorem x59 : Excluded 11 b59 := by
  exact mixed_short_row 11 b59 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8]] (by decide +kernel)

private theorem x55 : Excluded 11 b55 := by
  apply split 11 b55 ⟨6,by decide⟩ [[0,1,2,3,4,5,10,9,8,7,6]] (by decide +kernel) [b56,b57,b58,b59] (by decide +kernel)
  exact ⟨x56,⟨x57,⟨x58,⟨x59,True.intro⟩⟩⟩⟩

private theorem x61 : Excluded 11 b61 := by
  exact copy 11 b51 b61 0x1d09518a418820 (by decide +kernel) x51

private theorem x62 : Excluded 11 b62 := by
  exact copy 11 b51 b62 0x1d09518a400443 (by decide +kernel) x51

private theorem x63 : Excluded 11 b63 := by
  exact copy 11 b59 b63 0x1d09518a418820 (by decide +kernel) x59

private theorem x60 : Excluded 11 b60 := by
  apply split 11 b60 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8,7]] (by decide +kernel) [b61,b62,b63] (by decide +kernel)
  exact ⟨x61,⟨x62,⟨x63,True.intro⟩⟩⟩

private theorem x64 : Excluded 11 b64 := by
  exact copy 11 b1 b64 0x22190a63a12a (by decide +kernel) x1

private theorem x50 : Excluded 11 b50 := by
  apply split 11 b50 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b51,b54,b55,b60,b64] (by decide +kernel)
  exact ⟨x51,⟨x54,⟨x55,⟨x60,⟨x64,True.intro⟩⟩⟩⟩⟩

private theorem x66 : Excluded 11 b66 := by
  exact copy 11 b51 b66 0x14c74254101062 (by decide +kernel) x51

private theorem x68 : Excluded 11 b68 := by
  exact copy 11 b53 b68 0x154941cc101062 (by decide +kernel) x53

private theorem x69 : Excluded 11 b69 := by
  exact copy 11 b1 b69 0x22190aa4a0e6 (by decide +kernel) x1

private theorem x70 : Excluded 11 b70 := by
  exact mixed_short_row 11 b70 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8]] (by decide +kernel)

private theorem x67 : Excluded 11 b67 := by
  apply split 11 b67 ⟨6,by decide⟩ [[0,1,2,3,4,5,10,9,8,7,6]] (by decide +kernel) [b68,b69,b70] (by decide +kernel)
  exact ⟨x68,⟨x69,⟨x70,True.intro⟩⟩⟩

private theorem x72 : Excluded 11 b72 := by
  exact copy 11 b52 b72 0x14ca4a0e101062 (by decide +kernel) x52

private theorem x73 : Excluded 11 b73 := by
  exact copy 11 b70 b73 0x1d09518a418820 (by decide +kernel) x70

private theorem x71 : Excluded 11 b71 := by
  apply split 11 b71 ⟨7,by decide⟩ [[0,1,2,3,4,5,6,10,9,8,7]] (by decide +kernel) [b72,b73] (by decide +kernel)
  exact ⟨x72,⟨x73,True.intro⟩⟩

private theorem x74 : Excluded 11 b74 := by
  exact copy 11 b1 b74 0x22190a63a12a (by decide +kernel) x1

private theorem x65 : Excluded 11 b65 := by
  apply mixed_mark_step 11 b65 ⟨2,by decide⟩ [[10,9,8,7,6,5,3,4,0,1]] (by decide +kernel)
  apply split 11 (b65.confirmTwo 2) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b66,b67,b71,b74] (by decide +kernel)
  exact ⟨x66,⟨x67,⟨x71,⟨x74,True.intro⟩⟩⟩⟩

private theorem x77 : Excluded 11 b77 := by
  exact mixed_short_row 11 b77 ⟨2,by decide⟩ [[0,1,10,9,8,7,6,5,4,3]] (by decide +kernel)

private theorem x78 : Excluded 11 b78 := by
  exact mixed_short_row 11 b78 ⟨2,by decide⟩ [[7,6,5,10,9,8,3,4,0,1]] (by decide +kernel)

private theorem x79 : Excluded 11 b79 := by
  apply mixed_edge_step 11 b79 (by decide) ⟨9,by decide⟩ ⟨3,by decide⟩ [[7,8,3,2,1,0,4,5,6,10]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b79.addOld 9 3) ⟨2,by decide⟩ [[10,9,3,8,7,6,5,4,0,1]] (by decide +kernel)

private theorem x76 : Excluded 11 b76 := by
  apply split 11 b76 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b77,b78,b79] (by decide +kernel)
  exact ⟨x77,⟨x78,⟨x79,True.intro⟩⟩⟩

private theorem x80 : Excluded 11 b80 := by
  apply mixed_mark_step 11 b80 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  apply mixed_edge_step 11 (b80.confirmTwo 10) (by decide) ⟨10,by decide⟩ ⟨8,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) (by decide +kernel)
  exact marked_near_large 11 ((b80.confirmTwo 10).addOld 10 8) ⟨10,by decide⟩ ⟨8,by decide⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem x81 : Excluded 11 b81 := by
  apply mixed_mark_step 11 b81 ⟨6,by decide⟩ [[10,9,7,8,3,2,1,0,4,5]] (by decide +kernel)
  apply mixed_mark_step 11 (b81.confirmTwo 6) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 ((b81.confirmTwo 6).confirmTwo 10) (by decide +kernel)

private theorem x75 : Excluded 11 b75 := by
  apply split 11 b75 ⟨7,by decide⟩ [[10,9,8,3,2,1,0,4,5,6,7]] (by decide +kernel) [b76,b80,b81] (by decide +kernel)
  exact ⟨x76,⟨x80,⟨x81,True.intro⟩⟩⟩

private theorem x83 : Excluded 11 b83 := by
  apply mixed_mark_step 11 b83 ⟨2,by decide⟩ [[0,1,10,9,8,7,6,5,4,3]] (by decide +kernel)
  apply mixed_mark_step 11 (b83.confirmTwo 2) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 ((b83.confirmTwo 2).confirmTwo 10) (by decide +kernel)

private theorem x84 : Excluded 11 b84 := by
  exact copy 11 b75 b84 0x1d09518a418820 (by decide +kernel) x75

private theorem x82 : Excluded 11 b82 := by
  apply split 11 b82 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b83,b84] (by decide +kernel)
  exact ⟨x83,⟨x84,True.intro⟩⟩

private theorem x49 : Excluded 11 b49 := by
  apply split 11 b49 ⟨3,by decide⟩ [[10,9,8,7,6,5,4,0,1,2,3]] (by decide +kernel) [b50,b65,b75,b82] (by decide +kernel)
  exact ⟨x50,⟨x65,⟨x75,⟨x82,True.intro⟩⟩⟩⟩

private theorem x86 : Excluded 11 b86 := by
  exact copy 11 b65 b86 0x2928398a400443 (by decide +kernel) x65

private theorem x87 : Excluded 11 b87 := by
  exact copy 11 b67 b87 0x2928398a400443 (by decide +kernel) x67

private theorem x88 : Excluded 11 b88 := by
  exact copy 11 b71 b88 0x2928398a400443 (by decide +kernel) x71

private theorem x89 : Excluded 11 b89 := by
  exact copy 11 b1 b89 0x22190a63a12a (by decide +kernel) x1

private theorem x85 : Excluded 11 b85 := by
  apply mixed_mark_step 11 b85 ⟨1,by decide⟩ [[10,9,8,7,6,5,0,4,3,2]] (by decide +kernel)
  apply mixed_mark_step 11 (b85.confirmTwo 1) ⟨3,by decide⟩ [[10,9,8,7,6,5,4,0,1,2]] (by decide +kernel)
  apply split 11 ((b85.confirmTwo 1).confirmTwo 3) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b86,b87,b88,b89] (by decide +kernel)
  exact ⟨x86,⟨x87,⟨x88,⟨x89,True.intro⟩⟩⟩⟩

private theorem x91 : Excluded 11 b91 := by
  exact copy 11 b75 b91 0x2928398a400443 (by decide +kernel) x75

private theorem x92 : Excluded 11 b92 := by
  exact mixed_short_row 11 b92 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)

private theorem x90 : Excluded 11 b90 := by
  apply split 11 b90 ⟨3,by decide⟩ [[10,9,8,7,6,5,4,0,1,2,3]] (by decide +kernel) [b91,b92] (by decide +kernel)
  exact ⟨x91,⟨x92,True.intro⟩⟩

private theorem x94 : Excluded 11 b94 := by
  exact copy 11 b82 b94 0x2928398a400443 (by decide +kernel) x82

private theorem x95 : Excluded 11 b95 := by
  exact copy 11 b92 b95 0x2928398a400443 (by decide +kernel) x92

private theorem x93 : Excluded 11 b93 := by
  apply split 11 b93 ⟨3,by decide⟩ [[10,9,8,7,6,5,4,0,1,2,3]] (by decide +kernel) [b94,b95] (by decide +kernel)
  exact ⟨x94,⟨x95,True.intro⟩⟩

private theorem x48 : Excluded 11 b48 := by
  apply split 11 b48 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b49,b85,b90,b93] (by decide +kernel)
  exact ⟨x49,⟨x85,⟨x90,⟨x93,True.intro⟩⟩⟩⟩

private theorem x99 : Excluded 11 b99 := by
  exact copy 11 b1 b99 0x2928398a008864 (by decide +kernel) x1

private theorem x100 : Excluded 11 b100 := by
  apply mixed_mark_step 11 b100 ⟨3,by decide⟩ [[4,5,6,7,8,9,10,0,1,2]] (by decide +kernel)
  apply mixed_mark_step 11 (b100.confirmTwo 3) ⟨4,by decide⟩ [[10,9,8,7,6,5,0,1,2,3]] (by decide +kernel)
  apply mixed_mark_step 11 ((b100.confirmTwo 3).confirmTwo 4) ⟨6,by decide⟩ [[1,2,3,4,5,0,10,9,8,7]] (by decide +kernel)
  apply mixed_mark_step 11 (((b100.confirmTwo 3).confirmTwo 4).confirmTwo 6) ⟨8,by decide⟩ [[9,10,0,1,2,3,4,5,6,7]] (by decide +kernel)
  apply mixed_mark_step 11 ((((b100.confirmTwo 3).confirmTwo 4).confirmTwo 6).confirmTwo 8) ⟨9,by decide⟩ [[10,0,1,2,3,4,5,6,7,8]] (by decide +kernel)
  apply mixed_mark_step 11 (((((b100.confirmTwo 3).confirmTwo 4).confirmTwo 6).confirmTwo 8).confirmTwo 9) ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel)
  exact many_marks 11 ((((((b100.confirmTwo 3).confirmTwo 4).confirmTwo 6).confirmTwo 8).confirmTwo 9).confirmTwo 10) (by decide +kernel)

private theorem x98 : Excluded 11 b98 := by
  apply split 11 b98 ⟨2,by decide⟩ [[1,0,10,9,8,7,6,5,4,3,2]] (by decide +kernel) [b99,b100] (by decide +kernel)
  exact ⟨x99,⟨x100,True.intro⟩⟩

private theorem x101 : Excluded 11 b101 := by
  exact copy 11 b1 b101 0x14941cc520c41 (by decide +kernel) x1

private theorem x103 : Excluded 11 b103 := by
  exact mixed_short_row 11 b103 ⟨3,by decide⟩ [[4,5,6,7,8,9,10,0,1,2]] (by decide +kernel)

private theorem x104 : Excluded 11 b104 := by
  exact copy 11 b1 b104 0x2928398a008864 (by decide +kernel) x1

private theorem x102 : Excluded 11 b102 := by
  apply mixed_mark_step 11 b102 ⟨6,by decide⟩ [[0,10,9,8,7,1,2,3,4,5]] (by decide +kernel)
  apply split 11 (b102.confirmTwo 6) ⟨2,by decide⟩ [[1,0,10,9,8,7,6,5,4,3,2]] (by decide +kernel) [b103,b104] (by decide +kernel)
  exact ⟨x103,⟨x104,True.intro⟩⟩

private theorem x97 : Excluded 11 b97 := by
  apply split 11 b97 ⟨1,by decide⟩ [[0,10,9,8,7,6,5,4,3,2,1]] (by decide +kernel) [b98,b101,b102] (by decide +kernel)
  exact ⟨x98,⟨x101,⟨x102,True.intro⟩⟩⟩

private theorem x107 : Excluded 11 b107 := by
  exact copy 11 b48 b107 0x94941cc520c20 (by decide +kernel) x48

private theorem x108 : Excluded 11 b108 := by
  exact copy 11 b48 b108 0x10625250731401 (by decide +kernel) x48

private theorem x106 : Excluded 11 b106 := by
  apply split 11 b106 ⟨1,by decide⟩ [[4,3,2,10,9,8,7,6,5,0,1]] (by decide +kernel) [b107,b108] (by decide +kernel)
  exact ⟨x107,⟨x108,True.intro⟩⟩

private theorem x109 : Excluded 11 b109 := by
  exact copy 11 b48 b109 0x2928398a418820 (by decide +kernel) x48

private theorem x110 : Excluded 11 b110 := by
  exact copy 11 b48 b110 0xc8531d0950820 (by decide +kernel) x48

private theorem x105 : Excluded 11 b105 := by
  apply split 11 b105 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b106,b109,b110] (by decide +kernel)
  exact ⟨x106,⟨x109,⟨x110,True.intro⟩⟩⟩

private theorem x111 : Excluded 11 b111 := by
  exact copy 11 b97 b111 0x2928398a008864 (by decide +kernel) x97

private theorem x113 : Excluded 11 b113 := by
  exact copy 11 b1 b113 0x2928398a418820 (by decide +kernel) x1

private theorem x114 : Excluded 11 b114 := by
  exact copy 11 b48 b114 0x2928398a418820 (by decide +kernel) x48

private theorem x115 : Excluded 11 b115 := by
  exact copy 11 b97 b115 0x18e84a8a418820 (by decide +kernel) x97

private theorem x116 : Excluded 11 b116 := by
  exact copy 11 b105 b116 0x22190a63a12a (by decide +kernel) x105

private theorem x117 : Excluded 11 b117 := by
  exact copy 11 b97 b117 0x2928398a418820 (by decide +kernel) x97

private theorem x112 : Excluded 11 b112 := by
  apply split 11 b112 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b113,b114,b115,b116,b117] (by decide +kernel)
  exact ⟨x113,⟨x114,⟨x115,⟨x116,⟨x117,True.intro⟩⟩⟩⟩⟩

private theorem x118 : Excluded 11 b118 := by
  exact copy 11 b48 b118 0x22190a63a12a (by decide +kernel) x48

private theorem x119 : Excluded 11 b119 := by
  exact copy 11 b1 b119 0x22190a63a12a (by decide +kernel) x1

private theorem x96 : Excluded 11 b96 := by
  apply split 11 b96 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b97,b105,b111,b112,b118,b119] (by decide +kernel)
  exact ⟨x97,⟨x105,⟨x111,⟨x112,⟨x118,⟨x119,True.intro⟩⟩⟩⟩⟩⟩

private theorem x124 : Excluded 11 b124 := by
  exact mixed_short_row 11 b124 ⟨2,by decide⟩ [[0,1,10,9,8,7,6,5,4,3]] (by decide +kernel)

private theorem x125 : Excluded 11 b125 := by
  exact copy 11 b1 b125 0x22190a63a12a (by decide +kernel) x1

private theorem x123 : Excluded 11 b123 := by
  apply split 11 b123 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b124,b125] (by decide +kernel)
  exact ⟨x124,⟨x125,True.intro⟩⟩

private theorem x126 : Excluded 11 b126 := by
  exact copy 11 b123 b126 0x29283980110c85 (by decide +kernel) x123

private theorem x127 : Excluded 11 b127 := by
  exact copy 11 b1 b127 0x22190a63a12a (by decide +kernel) x1

private theorem x122 : Excluded 11 b122 := by
  apply split 11 b122 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b123,b126,b127] (by decide +kernel)
  exact ⟨x123,⟨x126,⟨x127,True.intro⟩⟩⟩

private theorem x128 : Excluded 11 b128 := by
  exact copy 11 b1 b128 0x29283980110c85 (by decide +kernel) x1

private theorem x130 : Excluded 11 b130 := by
  apply mixed_edge_step 11 b130 (by decide) ⟨10,by decide⟩ ⟨1,by decide⟩ [[0,1,2,3,4,5,6,7,8,9]] (by decide +kernel) (by decide +kernel)
  exact mixed_short_row 11 (b130.addOld 10 1) ⟨7,by decide⟩ [[2,3,4,5,6,0,1,10,9,8]] (by decide +kernel)

private theorem x131 : Excluded 11 b131 := by
  exact copy 11 b96 b131 0x292520c41018e8 (by decide +kernel) x96

private theorem x132 : Excluded 11 b132 := by
  exact copy 11 b1 b132 0x22190a63a12a (by decide +kernel) x1

private theorem x129 : Excluded 11 b129 := by
  apply split 11 b129 ⟨8,by decide⟩ [[10,9,5,4,3,2,1,0,6,7,8]] (by decide +kernel) [b130,b131,b132] (by decide +kernel)
  exact ⟨x130,⟨x131,⟨x132,True.intro⟩⟩⟩

private theorem x133 : Excluded 11 b133 := by
  exact copy 11 b96 b133 0x22190a63a12a (by decide +kernel) x96

private theorem x121 : Excluded 11 b121 := by
  apply split 11 b121 ⟨5,by decide⟩ [[10,9,8,7,6,0,1,2,3,4,5]] (by decide +kernel) [b122,b128,b129,b133] (by decide +kernel)
  exact ⟨x122,⟨x128,⟨x129,⟨x133,True.intro⟩⟩⟩⟩

private theorem x134 : Excluded 11 b134 := by
  exact copy 11 b38 b134 0x2928398a418820 (by decide +kernel) x38

private theorem x135 : Excluded 11 b135 := by
  exact copy 11 b96 b135 0x2928398a418820 (by decide +kernel) x96

private theorem x137 : Excluded 11 b137 := by
  exact copy 11 b129 b137 0x29283980110c85 (by decide +kernel) x129

private theorem x138 : Excluded 11 b138 := by
  exact copy 11 b96 b138 0x2928398a418820 (by decide +kernel) x96

private theorem x139 : Excluded 11 b139 := by
  exact copy 11 b1 b139 0x29283980110c85 (by decide +kernel) x1

private theorem x136 : Excluded 11 b136 := by
  apply split 11 b136 ⟨5,by decide⟩ [[10,9,8,7,6,0,1,2,3,4,5]] (by decide +kernel) [b137,b138,b139] (by decide +kernel)
  exact ⟨x137,⟨x138,⟨x139,True.intro⟩⟩⟩

private theorem x140 : Excluded 11 b140 := by
  exact copy 11 b96 b140 0x443214c742540 (by decide +kernel) x96

private theorem x120 : Excluded 11 b120 := by
  apply split 11 b120 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b121,b134,b135,b136,b140] (by decide +kernel)
  exact ⟨x121,⟨x134,⟨x135,⟨x136,⟨x140,True.intro⟩⟩⟩⟩⟩

private theorem x144 : Excluded 11 b144 := by
  exact copy 11 b48 b144 0x864298e84a820 (by decide +kernel) x48

private theorem x145 : Excluded 11 b145 := by
  exact copy 11 b96 b145 0xc8531d0950820 (by decide +kernel) x96

private theorem x146 : Excluded 11 b146 := by
  exact copy 11 b96 b146 0x22190a63a12a (by decide +kernel) x96

private theorem x147 : Excluded 11 b147 := by
  exact copy 11 b48 b147 0x22190a63a12a (by decide +kernel) x48

private theorem x143 : Excluded 11 b143 := by
  apply split 11 b143 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b144,b145,b146,b147] (by decide +kernel)
  exact ⟨x144,⟨x145,⟨x146,⟨x147,True.intro⟩⟩⟩⟩

private theorem x148 : Excluded 11 b148 := by
  exact copy 11 b96 b148 0x292800443214c7 (by decide +kernel) x96

private theorem x149 : Excluded 11 b149 := by
  exact copy 11 b48 b149 0x292800443214c7 (by decide +kernel) x48

private theorem x151 : Excluded 11 b151 := by
  exact copy 11 b48 b151 0x864298e84a820 (by decide +kernel) x48

private theorem x152 : Excluded 11 b152 := by
  exact copy 11 b96 b152 0x22190a63a12a (by decide +kernel) x96

private theorem x150 : Excluded 11 b150 := by
  apply split 11 b150 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b151,b152] (by decide +kernel)
  exact ⟨x151,⟨x152,True.intro⟩⟩

private theorem x142 : Excluded 11 b142 := by
  apply split 11 b142 ⟨7,by decide⟩ [[10,9,8,0,1,2,3,4,5,6,7]] (by decide +kernel) [b143,b148,b149,b150] (by decide +kernel)
  exact ⟨x143,⟨x148,⟨x149,⟨x150,True.intro⟩⟩⟩⟩

private theorem x153 : Excluded 11 b153 := by
  exact copy 11 b90 b153 0x2928398a418820 (by decide +kernel) x90

private theorem x154 : Excluded 11 b154 := by
  exact copy 11 b96 b154 0x2928398a418820 (by decide +kernel) x96

private theorem x156 : Excluded 11 b156 := by
  exact copy 11 b48 b156 0xc8531d0950820 (by decide +kernel) x48

private theorem x157 : Excluded 11 b157 := by
  exact copy 11 b48 b157 0x22190a63a12a (by decide +kernel) x48

private theorem x155 : Excluded 11 b155 := by
  apply split 11 b155 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b156,b157] (by decide +kernel)
  exact ⟨x156,⟨x157,True.intro⟩⟩

private theorem x141 : Excluded 11 b141 := by
  apply split 11 b141 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b142,b153,b154,b155] (by decide +kernel)
  exact ⟨x142,⟨x153,⟨x154,⟨x155,True.intro⟩⟩⟩⟩

private theorem x159 : Excluded 11 b159 := by
  exact copy 11 b1 b159 0x443214c742540 (by decide +kernel) x1

private theorem x160 : Excluded 11 b160 := by
  exact copy 11 b141 b160 0x22190a63a12a (by decide +kernel) x141

private theorem x161 : Excluded 11 b161 := by
  exact copy 11 b120 b161 0x22190a63a12a (by decide +kernel) x120

private theorem x162 : Excluded 11 b162 := by
  exact copy 11 b48 b162 0x22190a63a12a (by decide +kernel) x48

private theorem x163 : Excluded 11 b163 := by
  exact copy 11 b44 b163 0x1cc520c4102548 (by decide +kernel) x44

private theorem x158 : Excluded 11 b158 := by
  apply split 11 b158 ⟨10,by decide⟩ [[0,1,2,3,4,5,6,7,8,9,10]] (by decide +kernel) [b159,b160,b161,b162,b163] (by decide +kernel)
  exact ⟨x159,⟨x160,⟨x161,⟨x162,⟨x163,True.intro⟩⟩⟩⟩⟩

private theorem x166 : Excluded 11 b166 := by
  exact copy 11 b1 b166 0x14941cc520c41 (by decide +kernel) x1

private theorem x167 : Excluded 11 b167 := by
  exact copy 11 b96 b167 0x14941cc520c41 (by decide +kernel) x96

private theorem x168 : Excluded 11 b168 := by
  exact copy 11 b98 b168 0x864298e84a801 (by decide +kernel) x98

private theorem x169 : Excluded 11 b169 := by
  exact copy 11 b158 b169 0x22190a63a12a (by decide +kernel) x158

private theorem x165 : Excluded 11 b165 := by
  apply split 11 b165 ⟨1,by decide⟩ [[0,10,9,8,7,6,5,4,3,2,1]] (by decide +kernel) [b166,b167,b168,b169] (by decide +kernel)
  exact ⟨x166,⟨x167,⟨x168,⟨x169,True.intro⟩⟩⟩⟩

private theorem x170 : Excluded 11 b170 := by
  exact copy 11 b44 b170 0x2928398a418820 (by decide +kernel) x44

private theorem x171 : Excluded 11 b171 := by
  exact copy 11 b97 b171 0x2928398a418820 (by decide +kernel) x97

private theorem x172 : Excluded 11 b172 := by
  exact copy 11 b120 b172 0x2928398a418820 (by decide +kernel) x120

private theorem x173 : Excluded 11 b173 := by
  exact copy 11 b158 b173 0x2928398a418820 (by decide +kernel) x158

private theorem x164 : Excluded 11 b164 := by
  apply split 11 b164 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b165,b170,b171,b172,b173] (by decide +kernel)
  exact ⟨x165,⟨x170,⟨x171,⟨x172,⟨x173,True.intro⟩⟩⟩⟩⟩

private theorem x0 : Excluded 11 b0 := by
  apply split 11 b0 ⟨0,by decide⟩ [[10,9,8,7,6,5,4,3,2,1,0]] (by decide +kernel) [b1,b48,b96,b120,b141,b158,b164] (by decide +kernel)
  exact ⟨x1,⟨x48,⟨x96,⟨x120,⟨x141,⟨x158,⟨x164,True.intro⟩⟩⟩⟩⟩⟩⟩

theorem root_excluded : Excluded 11 (PackedBoard.pack (pathDiagram 11)) := by
  change Excluded 11 b0
  exact x0

end W402.LongestPath.Fixed.LocalCertificate.Capacity.Mixed11

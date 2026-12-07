prelude
import Init.Omega
import FleetHelpers.UncoveredPairNine
import FleetHelpers.MarkedRelabelling

namespace FleetHelpers.MarkedNineTransfer

open FleetHelpers.MarkedRelabelling

private theorem fixed1_1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 0 := by omega
  have z3 : x3 = 0 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 0 := by omega
  have z6 : x6 = 0 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 0 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 0 := by omega
  have z12 : x12 = 1 := by omega
  have z13 : x13 = 1 := by omega
  have z14 : x14 = 1 := by omega
  have z15 : x15 = 1 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 1 := by omega
  have z18 : x18 = 1 := by omega
  have z19 : x19 = 0 := by omega
  have z20 : x20 = 0 := by omega
  have z21 : x21 = 0 := by omega
  have z22 : x22 = 1 := by omega
  have z23 : x23 = 1 := by omega
  have z24 : x24 = 1 := by omega
  have z25 : x25 = 1 := by omega
  have z26 : x26 = 1 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

private theorem fixed2_1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 0 := by omega
  have z3 : x3 = 0 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 1 := by omega
  have z6 : x6 = 1 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 1 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 1 := by omega
  have z12 : x12 = 1 := by omega
  have z13 : x13 = 0 := by omega
  have z14 : x14 = 1 := by omega
  have z15 : x15 = 1 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 1 := by omega
  have z18 : x18 = 0 := by omega
  have z19 : x19 = 0 := by omega
  have z20 : x20 = 1 := by omega
  have z21 : x21 = 1 := by omega
  have z22 : x22 = 0 := by omega
  have z23 : x23 = 1 := by omega
  have z24 : x24 = 0 := by omega
  have z25 : x25 = 0 := by omega
  have z26 : x26 = 0 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

private theorem fixed2_2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 0 := by omega
  have z3 : x3 = 0 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 1 := by omega
  have z6 : x6 = 1 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 1 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 1 := by omega
  have z12 : x12 = 1 := by omega
  have z13 : x13 = 0 := by omega
  have z14 : x14 = 1 := by omega
  have z15 : x15 = 1 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 1 := by omega
  have z18 : x18 = 0 := by omega
  have z19 : x19 = 0 := by omega
  have z20 : x20 = 0 := by omega
  have z21 : x21 = 0 := by omega
  have z22 : x22 = 0 := by omega
  have z23 : x23 = 0 := by omega
  have z24 : x24 = 1 := by omega
  have z25 : x25 = 1 := by omega
  have z26 : x26 = 1 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

private theorem fixed2_3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 0 := by omega
  have z3 : x3 = 0 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 1 := by omega
  have z6 : x6 = 1 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 1 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 1 := by omega
  have z12 : x12 = 1 := by omega
  have z13 : x13 = 0 := by omega
  have z14 : x14 = 0 := by omega
  have z15 : x15 = 0 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 0 := by omega
  have z18 : x18 = 1 := by omega
  have z19 : x19 = 1 := by omega
  have z20 : x20 = 1 := by omega
  have z21 : x21 = 1 := by omega
  have z22 : x22 = 0 := by omega
  have z23 : x23 = 1 := by omega
  have z24 : x24 = 0 := by omega
  have z25 : x25 = 0 := by omega
  have z26 : x26 = 1 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

private theorem fixed3_1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 1 := by omega
  have z3 : x3 = 1 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 1 := by omega
  have z6 : x6 = 1 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 0 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 1 := by omega
  have z12 : x12 = 0 := by omega
  have z13 : x13 = 0 := by omega
  have z14 : x14 = 1 := by omega
  have z15 : x15 = 1 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 0 := by omega
  have z18 : x18 = 0 := by omega
  have z19 : x19 = 0 := by omega
  have z20 : x20 = 0 := by omega
  have z21 : x21 = 0 := by omega
  have z22 : x22 = 0 := by omega
  have z23 : x23 = 1 := by omega
  have z24 : x24 = 1 := by omega
  have z25 : x25 = 1 := by omega
  have z26 : x26 = 1 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

private theorem fixed3_2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 1 := by omega
  have z3 : x3 = 1 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 1 := by omega
  have z6 : x6 = 1 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 0 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 1 := by omega
  have z12 : x12 = 0 := by omega
  have z13 : x13 = 0 := by omega
  have z14 : x14 = 0 := by omega
  have z15 : x15 = 0 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 1 := by omega
  have z18 : x18 = 1 := by omega
  have z19 : x19 = 1 := by omega
  have z20 : x20 = 1 := by omega
  have z21 : x21 = 1 := by omega
  have z22 : x22 = 0 := by omega
  have z23 : x23 = 0 := by omega
  have z24 : x24 = 0 := by omega
  have z25 : x25 = 0 := by omega
  have z26 : x26 = 1 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

private theorem fixed3_3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (total : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17) (selected : 17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25))))))
    (b0 : x0 ≤ 1)
    (b1 : x1 ≤ 1)
    (b2 : x2 ≤ 1)
    (b3 : x3 ≤ 1)
    (b4 : x4 ≤ 1)
    (b5 : x5 ≤ 1)
    (b6 : x6 ≤ 1)
    (b7 : x7 ≤ 1)
    (b8 : x8 ≤ 1)
    (b9 : x9 ≤ 1)
    (b10 : x10 ≤ 1)
    (b11 : x11 ≤ 1)
    (b12 : x12 ≤ 1)
    (b13 : x13 ≤ 1)
    (b14 : x14 ≤ 1)
    (b15 : x15 ≤ 1)
    (b16 : x16 ≤ 1)
    (b17 : x17 ≤ 1)
    (b18 : x18 ≤ 1)
    (b19 : x19 ≤ 1)
    (b20 : x20 ≤ 1)
    (b21 : x21 ≤ 1)
    (b22 : x22 ≤ 1)
    (b23 : x23 ≤ 1)
    (b24 : x24 ≤ 1)
    (b25 : x25 ≤ 1)
    (b26 : x26 ≤ 1)
    : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26] = [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0] := by
  have z0 : x0 = 1 := by omega
  have z1 : x1 = 1 := by omega
  have z2 : x2 = 1 := by omega
  have z3 : x3 = 1 := by omega
  have z4 : x4 = 1 := by omega
  have z5 : x5 = 1 := by omega
  have z6 : x6 = 1 := by omega
  have z7 : x7 = 1 := by omega
  have z8 : x8 = 0 := by omega
  have z9 : x9 = 1 := by omega
  have z10 : x10 = 1 := by omega
  have z11 : x11 = 1 := by omega
  have z12 : x12 = 0 := by omega
  have z13 : x13 = 0 := by omega
  have z14 : x14 = 0 := by omega
  have z15 : x15 = 0 := by omega
  have z16 : x16 = 0 := by omega
  have z17 : x17 = 1 := by omega
  have z18 : x18 = 1 := by omega
  have z19 : x19 = 1 := by omega
  have z20 : x20 = 0 := by omega
  have z21 : x21 = 0 := by omega
  have z22 : x22 = 0 := by omega
  have z23 : x23 = 1 := by omega
  have z24 : x24 = 1 := by omega
  have z25 : x25 = 1 := by omega
  have z26 : x26 = 0 := by omega
  simp only [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, z24, z25, z26]

def linkPairs : List Nat := [5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192]

def linkWeights (x : Nat → Nat) : List Nat := [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15, x 16, x 17, x 18, x 19, x 20, x 21, x 22, x 23, x 24, x 25, x 26]

def newLink (x : Nat → Nat) : List Nat :=
  ((linkPairs.zip (linkWeights x)).filter (fun p => p.2 == 1)).map Prod.fst

def totalLinks (x : Nat → Nat) : Nat := ((((x 0 + (x 1 + x 2)) + (x 3 + (x 4 + x 5))) + ((x 6 + (x 7 + x 8)) + ((x 9 + x 10) + (x 11 + x 12)))) + (((x 13 + (x 14 + x 15)) + ((x 16 + x 17) + (x 18 + x 19))) + ((x 20 + (x 21 + x 22)) + ((x 23 + x 24) + (x 25 + x 26)))))

def faces : Nat → List (Nat × Nat × Nat)
  | 0 => [(0, 2, 4), (1, 3, 4), (0, 5, 7), (1, 6, 7), (2, 9, 12), (3, 10, 12), (4, 11, 12), (5, 9, 13), (6, 10, 13), (7, 11, 13), (8, 12, 13), (2, 14, 17), (3, 15, 17), (4, 16, 17), (5, 14, 18), (6, 15, 18), (7, 16, 18), (8, 17, 18), (9, 14, 19), (10, 15, 19), (11, 16, 19), (0, 20, 22), (1, 21, 22), (2, 20, 23), (3, 21, 23), (5, 20, 24), (6, 21, 24), (8, 23, 24), (9, 20, 25), (10, 21, 25), (11, 22, 25), (14, 20, 26), (15, 21, 26), (16, 22, 26)]
  | 1 => [(0, 2, 4), (1, 3, 4), (2, 5, 8), (3, 6, 8), (2, 9, 12), (3, 10, 12), (5, 9, 13), (6, 10, 13), (7, 11, 13), (0, 14, 16), (1, 15, 16), (4, 16, 17), (5, 14, 18), (6, 15, 18), (7, 16, 18), (8, 17, 18), (9, 14, 19), (10, 15, 19), (11, 16, 19), (12, 17, 19), (0, 20, 22), (1, 21, 22), (4, 22, 23), (5, 20, 24), (6, 21, 24), (7, 22, 24), (8, 23, 24), (9, 20, 25), (10, 21, 25), (11, 22, 25), (12, 23, 25), (14, 20, 26), (15, 21, 26), (17, 23, 26)]
  | 2 => [(2, 5, 8), (3, 6, 8), (4, 7, 8), (2, 9, 12), (3, 10, 12), (4, 11, 12), (5, 9, 13), (6, 10, 13), (7, 11, 13), (0, 14, 16), (1, 15, 16), (2, 14, 17), (3, 15, 17), (4, 16, 17), (5, 14, 18), (6, 15, 18), (7, 16, 18), (9, 14, 19), (10, 15, 19), (11, 16, 19), (0, 20, 22), (1, 21, 22), (2, 20, 23), (3, 21, 23), (4, 22, 23), (5, 20, 24), (6, 21, 24), (7, 22, 24), (9, 20, 25), (10, 21, 25), (11, 22, 25), (17, 23, 26), (18, 24, 26), (19, 25, 26)]
  | _ => []

def faceCosts (x : Nat → Nat) (f : Nat × Nat × Nat) : Nat := x f.1 + (x f.2.1 + x f.2.2)

def triangleReceipt (parent : Nat) : Bool :=
  match eightParents[parent]? with
  | none => false
  | some old =>
    let encoded := (faces parent).map (fun f =>
      let p := linkPairs[f.1]?.getD 0
      let q := linkPairs[f.2.1]?.getD 0
      let r := linkPairs[f.2.2]?.getD 0
      if p != q && p != r && q != r && pop 8 (p ||| q ||| r) == 3 then p ||| q ||| r else 0)
    encoded == old

theorem allOldTriangleConstraints : allOf triangleReceipt [0,1,2] = true := by decide +kernel

private theorem branch1 (x : Nat → Nat) (total : totalLinks x = 17)
    (bounded : ∀ i, i < 27 → x i ≤ 1)
    (legal : ∀ t ∈ faces 0, faceCosts x t ≤ 2) :
    ∃ (row : Nat × List Nat × Nat × List Nat), row ∈ eightToNine ∧ row.1 = 0 ∧ newLink x = row.2.1 := by
  have b0 := bounded 0 (by decide)
  have b1 := bounded 1 (by decide)
  have b2 := bounded 2 (by decide)
  have b3 := bounded 3 (by decide)
  have b4 := bounded 4 (by decide)
  have b5 := bounded 5 (by decide)
  have b6 := bounded 6 (by decide)
  have b7 := bounded 7 (by decide)
  have b8 := bounded 8 (by decide)
  have b9 := bounded 9 (by decide)
  have b10 := bounded 10 (by decide)
  have b11 := bounded 11 (by decide)
  have b12 := bounded 12 (by decide)
  have b13 := bounded 13 (by decide)
  have b14 := bounded 14 (by decide)
  have b15 := bounded 15 (by decide)
  have b16 := bounded 16 (by decide)
  have b17 := bounded 17 (by decide)
  have b18 := bounded 18 (by decide)
  have b19 := bounded 19 (by decide)
  have b20 := bounded 20 (by decide)
  have b21 := bounded 21 (by decide)
  have b22 := bounded 22 (by decide)
  have b23 := bounded 23 (by decide)
  have b24 := bounded 24 (by decide)
  have b25 := bounded 25 (by decide)
  have b26 := bounded 26 (by decide)
  have h0 := legal (0, 2, 4) (by decide)
  have h1 := legal (1, 3, 4) (by decide)
  have h2 := legal (0, 5, 7) (by decide)
  have h3 := legal (1, 6, 7) (by decide)
  have h4 := legal (2, 9, 12) (by decide)
  have h5 := legal (3, 10, 12) (by decide)
  have h6 := legal (4, 11, 12) (by decide)
  have h7 := legal (5, 9, 13) (by decide)
  have h8 := legal (6, 10, 13) (by decide)
  have h9 := legal (7, 11, 13) (by decide)
  have h10 := legal (8, 12, 13) (by decide)
  have h11 := legal (2, 14, 17) (by decide)
  have h12 := legal (3, 15, 17) (by decide)
  have h13 := legal (4, 16, 17) (by decide)
  have h14 := legal (5, 14, 18) (by decide)
  have h15 := legal (6, 15, 18) (by decide)
  have h16 := legal (7, 16, 18) (by decide)
  have h17 := legal (8, 17, 18) (by decide)
  have h18 := legal (9, 14, 19) (by decide)
  have h19 := legal (10, 15, 19) (by decide)
  have h20 := legal (11, 16, 19) (by decide)
  have h21 := legal (0, 20, 22) (by decide)
  have h22 := legal (1, 21, 22) (by decide)
  have h23 := legal (2, 20, 23) (by decide)
  have h24 := legal (3, 21, 23) (by decide)
  have h25 := legal (5, 20, 24) (by decide)
  have h26 := legal (6, 21, 24) (by decide)
  have h27 := legal (8, 23, 24) (by decide)
  have h28 := legal (9, 20, 25) (by decide)
  have h29 := legal (10, 21, 25) (by decide)
  have h30 := legal (11, 22, 25) (by decide)
  have h31 := legal (14, 20, 26) (by decide)
  have h32 := legal (15, 21, 26) (by decide)
  have h33 := legal (16, 22, 26) (by decide)
  have alternatives := FleetHelpers.UncoveredPairNine.classified1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
  have vector : linkWeights x = [1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1] := fixed1_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total alternatives b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
  refine ⟨(0, [5, 6, 12, 20, 33, 34, 40, 48, 65, 66, 72, 80, 132, 136, 144, 160, 192], 0, [0, 1, 5, 3, 4, 7, 8, 6, 2]), by decide, rfl, ?_⟩
  unfold newLink
  rw [vector] <;> rfl

private theorem branch2 (x : Nat → Nat) (total : totalLinks x = 17)
    (bounded : ∀ i, i < 27 → x i ≤ 1)
    (legal : ∀ t ∈ faces 1, faceCosts x t ≤ 2) :
    ∃ (row : Nat × List Nat × Nat × List Nat), row ∈ eightToNine ∧ row.1 = 1 ∧ newLink x = row.2.1 := by
  have b0 := bounded 0 (by decide)
  have b1 := bounded 1 (by decide)
  have b2 := bounded 2 (by decide)
  have b3 := bounded 3 (by decide)
  have b4 := bounded 4 (by decide)
  have b5 := bounded 5 (by decide)
  have b6 := bounded 6 (by decide)
  have b7 := bounded 7 (by decide)
  have b8 := bounded 8 (by decide)
  have b9 := bounded 9 (by decide)
  have b10 := bounded 10 (by decide)
  have b11 := bounded 11 (by decide)
  have b12 := bounded 12 (by decide)
  have b13 := bounded 13 (by decide)
  have b14 := bounded 14 (by decide)
  have b15 := bounded 15 (by decide)
  have b16 := bounded 16 (by decide)
  have b17 := bounded 17 (by decide)
  have b18 := bounded 18 (by decide)
  have b19 := bounded 19 (by decide)
  have b20 := bounded 20 (by decide)
  have b21 := bounded 21 (by decide)
  have b22 := bounded 22 (by decide)
  have b23 := bounded 23 (by decide)
  have b24 := bounded 24 (by decide)
  have b25 := bounded 25 (by decide)
  have b26 := bounded 26 (by decide)
  have h0 := legal (0, 2, 4) (by decide)
  have h1 := legal (1, 3, 4) (by decide)
  have h2 := legal (2, 5, 8) (by decide)
  have h3 := legal (3, 6, 8) (by decide)
  have h4 := legal (2, 9, 12) (by decide)
  have h5 := legal (3, 10, 12) (by decide)
  have h6 := legal (5, 9, 13) (by decide)
  have h7 := legal (6, 10, 13) (by decide)
  have h8 := legal (7, 11, 13) (by decide)
  have h9 := legal (0, 14, 16) (by decide)
  have h10 := legal (1, 15, 16) (by decide)
  have h11 := legal (4, 16, 17) (by decide)
  have h12 := legal (5, 14, 18) (by decide)
  have h13 := legal (6, 15, 18) (by decide)
  have h14 := legal (7, 16, 18) (by decide)
  have h15 := legal (8, 17, 18) (by decide)
  have h16 := legal (9, 14, 19) (by decide)
  have h17 := legal (10, 15, 19) (by decide)
  have h18 := legal (11, 16, 19) (by decide)
  have h19 := legal (12, 17, 19) (by decide)
  have h20 := legal (0, 20, 22) (by decide)
  have h21 := legal (1, 21, 22) (by decide)
  have h22 := legal (4, 22, 23) (by decide)
  have h23 := legal (5, 20, 24) (by decide)
  have h24 := legal (6, 21, 24) (by decide)
  have h25 := legal (7, 22, 24) (by decide)
  have h26 := legal (8, 23, 24) (by decide)
  have h27 := legal (9, 20, 25) (by decide)
  have h28 := legal (10, 21, 25) (by decide)
  have h29 := legal (11, 22, 25) (by decide)
  have h30 := legal (12, 23, 25) (by decide)
  have h31 := legal (14, 20, 26) (by decide)
  have h32 := legal (15, 21, 26) (by decide)
  have h33 := legal (17, 23, 26) (by decide)
  have alternatives := FleetHelpers.UncoveredPairNine.classified2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
  rcases alternatives with case0 | case1 | case2
  ·
    have vector : linkWeights x = [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0] := fixed2_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total case0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
    refine ⟨(1, [5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 72, 129, 130, 136], 1, [0, 1, 8, 7, 5, 6, 2, 3, 4]), by decide, rfl, ?_⟩
    unfold newLink
    rw [vector] <;> rfl
  ·
    have vector : linkWeights x = [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1] := fixed2_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total case1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
    refine ⟨(1, [5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 72, 144, 160, 192], 0, [0, 1, 5, 2, 7, 8, 6, 3, 4]), by decide, rfl, ?_⟩
    unfold newLink
    rw [vector] <;> rfl
  ·
    have vector : linkWeights x = [1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1] := fixed2_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total case2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
    refine ⟨(1, [5, 6, 12, 17, 18, 20, 24, 33, 34, 36, 40, 80, 96, 129, 130, 136, 192], 0, [0, 1, 5, 2, 7, 8, 3, 6, 4]), by decide, rfl, ?_⟩
    unfold newLink
    rw [vector] <;> rfl

private theorem branch3 (x : Nat → Nat) (total : totalLinks x = 17)
    (bounded : ∀ i, i < 27 → x i ≤ 1)
    (legal : ∀ t ∈ faces 2, faceCosts x t ≤ 2) :
    ∃ (row : Nat × List Nat × Nat × List Nat), row ∈ eightToNine ∧ row.1 = 2 ∧ newLink x = row.2.1 := by
  have b0 := bounded 0 (by decide)
  have b1 := bounded 1 (by decide)
  have b2 := bounded 2 (by decide)
  have b3 := bounded 3 (by decide)
  have b4 := bounded 4 (by decide)
  have b5 := bounded 5 (by decide)
  have b6 := bounded 6 (by decide)
  have b7 := bounded 7 (by decide)
  have b8 := bounded 8 (by decide)
  have b9 := bounded 9 (by decide)
  have b10 := bounded 10 (by decide)
  have b11 := bounded 11 (by decide)
  have b12 := bounded 12 (by decide)
  have b13 := bounded 13 (by decide)
  have b14 := bounded 14 (by decide)
  have b15 := bounded 15 (by decide)
  have b16 := bounded 16 (by decide)
  have b17 := bounded 17 (by decide)
  have b18 := bounded 18 (by decide)
  have b19 := bounded 19 (by decide)
  have b20 := bounded 20 (by decide)
  have b21 := bounded 21 (by decide)
  have b22 := bounded 22 (by decide)
  have b23 := bounded 23 (by decide)
  have b24 := bounded 24 (by decide)
  have b25 := bounded 25 (by decide)
  have b26 := bounded 26 (by decide)
  have h0 := legal (2, 5, 8) (by decide)
  have h1 := legal (3, 6, 8) (by decide)
  have h2 := legal (4, 7, 8) (by decide)
  have h3 := legal (2, 9, 12) (by decide)
  have h4 := legal (3, 10, 12) (by decide)
  have h5 := legal (4, 11, 12) (by decide)
  have h6 := legal (5, 9, 13) (by decide)
  have h7 := legal (6, 10, 13) (by decide)
  have h8 := legal (7, 11, 13) (by decide)
  have h9 := legal (0, 14, 16) (by decide)
  have h10 := legal (1, 15, 16) (by decide)
  have h11 := legal (2, 14, 17) (by decide)
  have h12 := legal (3, 15, 17) (by decide)
  have h13 := legal (4, 16, 17) (by decide)
  have h14 := legal (5, 14, 18) (by decide)
  have h15 := legal (6, 15, 18) (by decide)
  have h16 := legal (7, 16, 18) (by decide)
  have h17 := legal (9, 14, 19) (by decide)
  have h18 := legal (10, 15, 19) (by decide)
  have h19 := legal (11, 16, 19) (by decide)
  have h20 := legal (0, 20, 22) (by decide)
  have h21 := legal (1, 21, 22) (by decide)
  have h22 := legal (2, 20, 23) (by decide)
  have h23 := legal (3, 21, 23) (by decide)
  have h24 := legal (4, 22, 23) (by decide)
  have h25 := legal (5, 20, 24) (by decide)
  have h26 := legal (6, 21, 24) (by decide)
  have h27 := legal (7, 22, 24) (by decide)
  have h28 := legal (9, 20, 25) (by decide)
  have h29 := legal (10, 21, 25) (by decide)
  have h30 := legal (11, 22, 25) (by decide)
  have h31 := legal (17, 23, 26) (by decide)
  have h32 := legal (18, 24, 26) (by decide)
  have h33 := legal (19, 25, 26) (by decide)
  have alternatives := FleetHelpers.UncoveredPairNine.classified3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33
  rcases alternatives with case0 | case1 | case2
  ·
    have vector : linkWeights x = [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] := fixed3_1 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total case0 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
    refine ⟨(2, [5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 65, 66, 136, 144, 160, 192], 1, [0, 1, 7, 2, 3, 4, 5, 8, 6]), by decide, rfl, ?_⟩
    unfold newLink
    rw [vector] <;> rfl
  ·
    have vector : linkWeights x = [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1] := fixed3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total case1 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
    refine ⟨(2, [5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 72, 80, 96, 129, 130, 192], 1, [0, 1, 7, 2, 3, 4, 8, 5, 6]), by decide, rfl, ?_⟩
    unfold newLink
    rw [vector] <;> rfl
  ·
    have vector : linkWeights x = [1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0] := fixed3_3 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 11) (x 12) (x 13) (x 14) (x 15) (x 16) (x 17) (x 18) (x 19) (x 20) (x 21) (x 22) (x 23) (x 24) (x 25) (x 26) total case2 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26
    refine ⟨(2, [5, 6, 9, 10, 12, 17, 18, 20, 33, 34, 36, 72, 80, 96, 136, 144, 160], 2, [0, 1, 5, 6, 7, 8, 2, 3, 4]), by decide, rfl, ?_⟩
    unfold newLink
    rw [vector] <;> rfl

private theorem allOfMember {α : Type} {p : α → Bool} {items : List α} {x : α}
    (valid : allOf p items = true) (h : x ∈ items) : p x = true := by
  induction items with
  | nil => cases h
  | cons a xs ih =>
    have yes : p a = true ∧ allOf p xs = true := by simpa [allOf] using valid
    rcases List.mem_cons.mp h with same | rest
    · simpa [same] using yes.1
    · exact ih yes.2 rest

theorem classifiedLinkRecord (parent : Nat) (within : parent < 3)
    (x : Nat → Nat) (total : totalLinks x = 17)
    (bounded : ∀ i, i < 27 → x i ≤ 1)
    (legal : ∀ t ∈ faces parent, faceCosts x t ≤ 2) : ∃ (r : Nat × List Nat × Nat × List Nat),
    r ∈ eightToNine ∧ r.1 = parent ∧ newLink x = r.2.1 := by
  have splitCases : parent = 0 ∨ parent = 1 ∨ parent = 2 := by omega
  rcases splitCases with rfl | rfl | rfl
  · exact branch1 x total bounded legal
  · exact branch2 x total bounded legal
  · exact branch3 x total bounded legal

theorem classifiedLift (parent : Nat) (within : parent < 3)
    (x : Nat → Nat) (total : totalLinks x = 17)
    (bounded : ∀ i, i < 27 → x i ≤ 1)
    (legal : ∀ t ∈ faces parent, faceCosts x t ≤ 2) :
    ∃ (next : Nat) (rho old target : List Nat), eightParents[parent]? = some old ∧
      nineParents[next]? = some target ∧
      matchesFamily 9 (old ++ (newLink x).map (fun p => p ||| 256)) target rho = true := by
  have exist : ∃ (r : Nat × List Nat × Nat × List Nat),
      r ∈ eightToNine ∧ r.1 = parent ∧ newLink x = r.2.1 := by
    have splitCases : parent = 0 ∨ parent = 1 ∨ parent = 2 := by omega
    rcases splitCases with rfl | rfl | rfl
    · exact branch1 x total bounded legal
    · exact branch2 x total bounded legal
    · exact branch3 x total bounded legal
  obtain ⟨⟨a,link,next,rho⟩, member, idx, eqLink⟩ := exist
  change a = parent at idx
  change newLink x = link at eqLink
  have checked := allOfMember markedNineMaps member
  subst a
  cases po : eightParents[parent]? with
  | none => simp [second, po] at checked
  | some old =>
    cases pn : nineParents[next]? with
    | none => simp [second, po, pn] at checked
    | some target =>
      refine ⟨next,rho,old,target,po,pn,?_⟩
      simpa [second, po, pn, eqLink] using checked

#print axioms allOldTriangleConstraints
#print axioms classifiedLinkRecord
#print axioms classifiedLift
end FleetHelpers.MarkedNineTransfer

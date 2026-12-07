prelude
import Init.Omega

namespace FleetHelpers.UncoveredPairNine

private theorem boundedZero {x : Nat} (bound : x ≤ 1) (notOne : x ≠ 1) : x = 0 := by omega

private theorem layer1leaf1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 1) (a2 : x9 = 1) (a3 : x14 = 1)
    (charge : ((((1*(x6 + (x21 + x24)) + 2*(x6 + (x10 + x13))) + (1*x3 + 2*(x0 + (x2 + x4)))) + ((2*(x6 + (x15 + x18)) + 1*x8) + (2*(x11 + (x22 + x25)) + 2*(x2 + (x9 + x12))))) + (((2*(x5 + (x9 + x13)) + 1*(x3 + (x21 + x23))) + (2*x16 + 2*(x2 + (x14 + x17)))) + ((2*(x9 + (x14 + x19)) + 2*(x1 + (x6 + x7))) + (1*(x8 + (x23 + x24)) + 2*(x14 + (x20 + x26)))))) ≤ 50) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 2*x13 + 17 = ((((1*(x6 + (x21 + x24)) + 2*(x6 + (x10 + x13))) + (1*x3 + 2*(x0 + (x2 + x4)))) + ((2*(x6 + (x15 + x18)) + 1*x8) + (2*(x11 + (x22 + x25)) + 2*(x2 + (x9 + x12))))) + (((2*(x5 + (x9 + x13)) + 1*(x3 + (x21 + x23))) + (2*x16 + 2*(x2 + (x14 + x17)))) + ((2*(x9 + (x14 + x19)) + 2*(x1 + (x6 + x7))) + (1*(x8 + (x23 + x24)) + 2*(x14 + (x20 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 1) (a2 : x9 = 1) (a3 : x14 = 0)
    (charge : ((((3*(x3 + (x21 + x23)) + 1*(x6 + (x21 + x24))) + (4*(x0 + (x2 + x4)) + 2*(x10 + (x15 + x19)))) + ((2*x26 + 2*(x11 + (x22 + x25))) + (4*(x2 + (x9 + x12)) + (2*(x5 + (x9 + x13)) + 3*(x8 + (x17 + x18)))))) + (((2*(x6 + (x10 + x13)) + 1*(x3 + (x15 + x17))) + (1*(x6 + (x15 + x18)) + 2*(x11 + (x16 + x19)))) + ((1*(x8 + (x23 + x24)) + 4*(x1 + (x6 + x7))) + (2*(x5 + (x20 + x24)) + (2*(x9 + (x20 + x25)) + 2*(x16 + (x22 + x26))))))) ≤ 78) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 12 = ((((3*(x3 + (x21 + x23)) + 1*(x6 + (x21 + x24))) + (4*(x0 + (x2 + x4)) + 2*(x10 + (x15 + x19)))) + ((2*x26 + 2*(x11 + (x22 + x25))) + (4*(x2 + (x9 + x12)) + (2*(x5 + (x9 + x13)) + 3*(x8 + (x17 + x18)))))) + (((2*(x6 + (x10 + x13)) + 1*(x3 + (x15 + x17))) + (1*(x6 + (x15 + x18)) + 2*(x11 + (x16 + x19)))) + ((1*(x8 + (x23 + x24)) + 4*(x1 + (x6 + x7))) + (2*(x5 + (x20 + x24)) + (2*(x9 + (x20 + x25)) + 2*(x16 + (x22 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 1) (a2 : x9 = 0) (a3 : x10 = 1)
    (charge : ((((1*(x6 + (x15 + x18)) + 1*(x6 + (x21 + x24))) + (1*(x11 + (x22 + x25)) + 2*(x0 + (x2 + x4)))) + ((2*x5 + 2*(x3 + (x10 + x12))) + (2*(x6 + (x10 + x13)) + 1*(x8 + (x17 + x18))))) + (((1*(x11 + (x16 + x19)) + 1*(x14 + (x20 + x26))) + (1*(x2 + (x14 + x17)) + 1*(x10 + (x15 + x19)))) + ((1*(x8 + (x23 + x24)) + 2*(x1 + (x6 + x7))) + (1*(x2 + (x20 + x23)) + (1*(x10 + (x21 + x25)) + 1*(x16 + (x22 + x26))))))) ≤ 42) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 10 = ((((1*(x6 + (x15 + x18)) + 1*(x6 + (x21 + x24))) + (1*(x11 + (x22 + x25)) + 2*(x0 + (x2 + x4)))) + ((2*x5 + 2*(x3 + (x10 + x12))) + (2*(x6 + (x10 + x13)) + 1*(x8 + (x17 + x18))))) + (((1*(x11 + (x16 + x19)) + 1*(x14 + (x20 + x26))) + (1*(x2 + (x14 + x17)) + 1*(x10 + (x15 + x19)))) + ((1*(x8 + (x23 + x24)) + 2*(x1 + (x6 + x7))) + (1*(x2 + (x20 + x23)) + (1*(x10 + (x21 + x25)) + 1*(x16 + (x22 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 1) (a2 : x9 = 0) (a3 : x10 = 0)
    (charge : (((1*(x16 + (x22 + x26)) + (2*(x0 + (x2 + x4)) + 2*(x3 + (x21 + x23)))) + (2*(x6 + (x15 + x18)) + (2*(x8 + (x12 + x13)) + 1*(x11 + (x22 + x25))))) + ((1*x26 + (1*x19 + 2*(x2 + (x14 + x17)))) + ((1*(x11 + (x16 + x19)) + 2*(x1 + (x6 + x7))) + (2*(x5 + (x20 + x24)) + 1*x25)))) ≤ 37) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 4 = (((1*(x16 + (x22 + x26)) + (2*(x0 + (x2 + x4)) + 2*(x3 + (x21 + x23)))) + (2*(x6 + (x15 + x18)) + (2*(x8 + (x12 + x13)) + 1*(x11 + (x22 + x25))))) + ((1*x26 + (1*x19 + 2*(x2 + (x14 + x17)))) + ((1*(x11 + (x16 + x19)) + 2*(x1 + (x6 + x7))) + (2*(x5 + (x20 + x24)) + 1*x25)))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 0) (a2 : x5 = 1) (a3 : x0 = 1)
    (charge : ((((4*x1 + 1*(x8 + (x12 + x13))) + (4*(x0 + (x2 + x4)) + (4*(x0 + (x5 + x7)) + 2*(x11 + (x22 + x25))))) + ((2*(x3 + (x10 + x12)) + 2*(x11 + (x16 + x19))) + (2*(x16 + (x22 + x26)) + (1*(x2 + (x9 + x12)) + 3*(x5 + (x9 + x13)))))) + (((2*(x3 + (x15 + x17)) + 1*(x8 + (x17 + x18))) + (1*(x2 + (x14 + x17)) + (3*(x5 + (x14 + x18)) + 2*(x8 + (x23 + x24))))) + ((2*x19 + 2*(x2 + (x20 + x23))) + (2*(x5 + (x20 + x24)) + (2*(x10 + (x21 + x25)) + 2*(x15 + (x21 + x26))))))) ≤ 82) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 16 = ((((4*x1 + 1*(x8 + (x12 + x13))) + (4*(x0 + (x2 + x4)) + (4*(x0 + (x5 + x7)) + 2*(x11 + (x22 + x25))))) + ((2*(x3 + (x10 + x12)) + 2*(x11 + (x16 + x19))) + (2*(x16 + (x22 + x26)) + (1*(x2 + (x9 + x12)) + 3*(x5 + (x9 + x13)))))) + (((2*(x3 + (x15 + x17)) + 1*(x8 + (x17 + x18))) + (1*(x2 + (x14 + x17)) + (3*(x5 + (x14 + x18)) + 2*(x8 + (x23 + x24))))) + ((2*x19 + 2*(x2 + (x20 + x23))) + (2*(x5 + (x20 + x24)) + (2*(x10 + (x21 + x25)) + 2*(x15 + (x21 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 0) (a2 : x5 = 1) (a3 : x0 = 0)
    (charge : ((((2*(x7 + (x11 + x13)) + 4*(x1 + (x3 + x4))) + (2*(x7 + (x16 + x18)) + 2*x19)) + ((1*(x8 + (x12 + x13)) + 2*(x11 + (x22 + x25))) + (3*(x2 + (x9 + x12)) + (1*(x5 + (x9 + x13)) + 2*(x16 + (x22 + x26)))))) + (((1*(x8 + (x17 + x18)) + 3*(x2 + (x14 + x17))) + (1*(x5 + (x14 + x18)) + 2*(x10 + (x15 + x19)))) + ((2*(x8 + (x23 + x24)) + 2*(x2 + (x20 + x23))) + (2*(x5 + (x20 + x24)) + (2*(x10 + (x21 + x25)) + 2*(x15 + (x21 + x26))))))) ≤ 70) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 4 = ((((2*(x7 + (x11 + x13)) + 4*(x1 + (x3 + x4))) + (2*(x7 + (x16 + x18)) + 2*x19)) + ((1*(x8 + (x12 + x13)) + 2*(x11 + (x22 + x25))) + (3*(x2 + (x9 + x12)) + (1*(x5 + (x9 + x13)) + 2*(x16 + (x22 + x26)))))) + (((1*(x8 + (x17 + x18)) + 3*(x2 + (x14 + x17))) + (1*(x5 + (x14 + x18)) + 2*(x10 + (x15 + x19)))) + ((2*(x8 + (x23 + x24)) + 2*(x2 + (x20 + x23))) + (2*(x5 + (x20 + x24)) + (2*(x10 + (x21 + x25)) + 2*(x15 + (x21 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf7 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 0) (a2 : x5 = 0) (a3 : x11 = 1)
    (charge : (((1*(x11 + (x22 + x25)) + (2*(x0 + (x2 + x4)) + 2*(x11 + (x16 + x19)))) + (2*(x2 + (x9 + x12)) + (2*(x7 + (x11 + x13)) + 2*(x3 + (x15 + x17))))) + ((1*(x10 + (x21 + x25)) + (2*x18 + 1*x10)) + ((1*(x1 + (x21 + x22)) + 2*(x8 + (x23 + x24))) + (1*x1 + 2*(x14 + (x20 + x26)))))) ≤ 38) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 5 = (((1*(x11 + (x22 + x25)) + (2*(x0 + (x2 + x4)) + 2*(x11 + (x16 + x19)))) + (2*(x2 + (x9 + x12)) + (2*(x7 + (x11 + x13)) + 2*(x3 + (x15 + x17))))) + ((1*(x10 + (x21 + x25)) + (2*x18 + 1*x10)) + ((1*(x1 + (x21 + x22)) + 2*(x8 + (x23 + x24))) + (1*x1 + 2*(x14 + (x20 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf8 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x6 = 0) (a2 : x5 = 0) (a3 : x11 = 0)
    (charge : (((1*x26 + (2*(x0 + (x2 + x4)) + 1*(x10 + (x15 + x19)))) + ((1*(x3 + (x10 + x12)) + 1*x25) + (1*(x2 + (x9 + x12)) + 2*x13))) + (((1*(x3 + (x15 + x17)) + 1*x19) + (1*(x2 + (x14 + x17)) + 2*(x7 + (x16 + x18)))) + ((2*(x1 + (x21 + x22)) + 2*(x8 + (x23 + x24))) + (1*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26)))))) ≤ 35) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 2 = (((1*x26 + (2*(x0 + (x2 + x4)) + 1*(x10 + (x15 + x19)))) + ((1*(x3 + (x10 + x12)) + 1*x25) + (1*(x2 + (x9 + x12)) + 2*x13))) + (((1*(x3 + (x15 + x17)) + 1*x19) + (1*(x2 + (x14 + x17)) + 2*(x7 + (x16 + x18)))) + ((2*(x1 + (x21 + x22)) + 2*(x8 + (x23 + x24))) + (1*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x1 = 1) (a3 : x5 = 1)
    (charge : ((((1*(x1 + (x6 + x7)) + 2*(x1 + (x3 + x4))) + (1*x6 + 1*(x0 + (x5 + x7)))) + ((1*x8 + 2*(x11 + (x16 + x19))) + (2*x25 + 2*(x3 + (x10 + x12))))) + (((2*(x5 + (x9 + x13)) + 2*(x3 + (x15 + x17))) + (2*(x5 + (x14 + x18)) + 2*x26)) + ((1*(x1 + (x21 + x22)) + 1*(x8 + (x23 + x24))) + (1*(x0 + (x20 + x22)) + (1*(x3 + (x21 + x23)) + 1*(x5 + (x20 + x24))))))) ≤ 44) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 11 = ((((1*(x1 + (x6 + x7)) + 2*(x1 + (x3 + x4))) + (1*x6 + 1*(x0 + (x5 + x7)))) + ((1*x8 + 2*(x11 + (x16 + x19))) + (2*x25 + 2*(x3 + (x10 + x12))))) + (((2*(x5 + (x9 + x13)) + 2*(x3 + (x15 + x17))) + (2*(x5 + (x14 + x18)) + 2*x26)) + ((1*(x1 + (x21 + x22)) + 1*(x8 + (x23 + x24))) + (1*(x0 + (x20 + x22)) + (1*(x3 + (x21 + x23)) + 1*(x5 + (x20 + x24))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x1 = 1) (a3 : x5 = 0)
    (charge : ((((4*x0 + 4*(x1 + (x3 + x4))) + (2*(x1 + (x6 + x7)) + 4*x13)) + ((2*(x11 + (x16 + x19)) + 4*(x3 + (x10 + x12))) + (2*(x1 + (x21 + x22)) + (2*(x7 + (x16 + x18)) + 1*(x8 + (x17 + x18)))))) + (((3*(x3 + (x15 + x17)) + 1*(x6 + (x15 + x18))) + (2*(x9 + (x14 + x19)) + (2*(x11 + (x22 + x25)) + 3*(x8 + (x23 + x24))))) + ((2*x26 + 1*(x3 + (x21 + x23))) + (1*(x6 + (x21 + x24)) + (2*(x9 + (x20 + x25)) + 2*(x14 + (x20 + x26))))))) ≤ 78) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 12 = ((((4*x0 + 4*(x1 + (x3 + x4))) + (2*(x1 + (x6 + x7)) + 4*x13)) + ((2*(x11 + (x16 + x19)) + 4*(x3 + (x10 + x12))) + (2*(x1 + (x21 + x22)) + (2*(x7 + (x16 + x18)) + 1*(x8 + (x17 + x18)))))) + (((3*(x3 + (x15 + x17)) + 1*(x6 + (x15 + x18))) + (2*(x9 + (x14 + x19)) + (2*(x11 + (x22 + x25)) + 3*(x8 + (x23 + x24))))) + ((2*x26 + 1*(x3 + (x21 + x23))) + (1*(x6 + (x21 + x24)) + (2*(x9 + (x20 + x25)) + 2*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x1 = 0) (a3 : x5 = 1)
    (charge : ((((1*(x11 + (x16 + x19)) + 2*x6) + (2*(x0 + (x5 + x7)) + 2*x8)) + ((1*(x16 + (x22 + x26)) + 2*(x3 + (x10 + x12))) + (2*(x5 + (x9 + x13)) + 1*x26))) + (((1*x19 + 2*(x3 + (x15 + x17))) + (2*(x5 + (x14 + x18)) + 1*(x11 + (x22 + x25)))) + ((1*x25 + 2*(x3 + (x21 + x23))) + (2*(x5 + (x20 + x24)) + 2*x4)))) ≤ 43) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 10 = ((((1*(x11 + (x16 + x19)) + 2*x6) + (2*(x0 + (x5 + x7)) + 2*x8)) + ((1*(x16 + (x22 + x26)) + 2*(x3 + (x10 + x12))) + (2*(x5 + (x9 + x13)) + 1*x26))) + (((1*x19 + 2*(x3 + (x15 + x17))) + (2*(x5 + (x14 + x18)) + 1*(x11 + (x22 + x25)))) + ((1*x25 + 2*(x3 + (x21 + x23))) + (2*(x5 + (x20 + x24)) + 2*x4)))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x1 = 0) (a3 : x5 = 0)
    (charge : ((((3*(x7 + (x11 + x13)) + 1*(x8 + (x12 + x13))) + (2*(x10 + (x21 + x25)) + 1*(x4 + (x11 + x12)))) + ((3*(x8 + (x23 + x24)) + 2*(x3 + (x10 + x12))) + (1*(x7 + (x16 + x18)) + 4*x26))) + (((3*(x4 + (x16 + x17)) + 1*(x3 + (x15 + x17))) + (3*(x6 + (x15 + x18)) + 4*(x9 + (x14 + x19)))) + ((2*x25 + 4*(x0 + (x20 + x22))) + (1*(x3 + (x21 + x23)) + 1*(x6 + (x21 + x24)))))) ≤ 66) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 0 = ((((3*(x7 + (x11 + x13)) + 1*(x8 + (x12 + x13))) + (2*(x10 + (x21 + x25)) + 1*(x4 + (x11 + x12)))) + ((3*(x8 + (x23 + x24)) + 2*(x3 + (x10 + x12))) + (1*(x7 + (x16 + x18)) + 4*x26))) + (((3*(x4 + (x16 + x17)) + 1*(x3 + (x15 + x17))) + (3*(x6 + (x15 + x18)) + 4*(x9 + (x14 + x19)))) + ((2*x25 + 4*(x0 + (x20 + x22))) + (1*(x3 + (x21 + x23)) + 1*(x6 + (x21 + x24)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 1) (a3 : x5 = 1)
    (charge : (((1*x26 + (1*(x10 + (x15 + x19)) + 2*(x0 + (x5 + x7)))) + ((1*x25 + 1*(x6 + (x10 + x13))) + (2*(x4 + (x11 + x12)) + 1*(x5 + (x9 + x13))))) + (((1*(x6 + (x15 + x18)) + 1*x19) + (2*(x4 + (x16 + x17)) + 1*(x5 + (x14 + x18)))) + ((2*(x1 + (x21 + x22)) + 2*(x8 + (x23 + x24))) + (1*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26)))))) ≤ 37) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 4 = (((1*x26 + (1*(x10 + (x15 + x19)) + 2*(x0 + (x5 + x7)))) + ((1*x25 + 1*(x6 + (x10 + x13))) + (2*(x4 + (x11 + x12)) + 1*(x5 + (x9 + x13))))) + (((1*(x6 + (x15 + x18)) + 1*x19) + (2*(x4 + (x16 + x17)) + 1*(x5 + (x14 + x18)))) + ((2*(x1 + (x21 + x22)) + 2*(x8 + (x23 + x24))) + (1*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 1) (a3 : x5 = 0)
    (charge : ((((3*x0 + 3*(x10 + (x21 + x25))) + (7*x18 + (7*(x1 + (x6 + x7)) + 1*((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26)))))))) + ((3*(x10 + (x15 + x19)) + (5*(x15 + (x21 + x26)) + 1*(x7 + (x16 + x18)))) + (7*(x4 + (x11 + x12)) + (2*(x6 + (x10 + x13)) + 5*x13)))) + (((1*x25 + 1*(x8 + (x12 + x13))) + (8*(x4 + (x16 + x17)) + (1*x26 + 6*(x9 + (x14 + x19))))) + ((1*(x1 + (x21 + x22)) + (2*(x11 + (x22 + x25)) + 5*(x0 + (x20 + x22)))) + (8*(x8 + (x23 + x24)) + (2*(x9 + (x20 + x25)) + 2*(x14 + (x20 + x26))))))) ≤ 159) : False := by
  have identity : 9*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 7 = ((((3*x0 + 3*(x10 + (x21 + x25))) + (7*x18 + (7*(x1 + (x6 + x7)) + 1*((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26)))))))) + ((3*(x10 + (x15 + x19)) + (5*(x15 + (x21 + x26)) + 1*(x7 + (x16 + x18)))) + (7*(x4 + (x11 + x12)) + (2*(x6 + (x10 + x13)) + 5*x13)))) + (((1*x25 + 1*(x8 + (x12 + x13))) + (8*(x4 + (x16 + x17)) + (1*x26 + 6*(x9 + (x14 + x19))))) + ((1*(x1 + (x21 + x22)) + (2*(x11 + (x22 + x25)) + 5*(x0 + (x20 + x22)))) + (8*(x8 + (x23 + x24)) + (2*(x9 + (x20 + x25)) + 2*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 0) (a3 : x5 = 1)
    (charge : ((((1*(x11 + (x22 + x25)) + 4*(x0 + (x5 + x7))) + (1*(x10 + (x15 + x19)) + 1*(x6 + (x10 + x13)))) + ((3*(x11 + (x16 + x19)) + 1*(x16 + (x22 + x26))) + (4*x12 + 3*(x5 + (x9 + x13))))) + (((3*(x6 + (x15 + x18)) + 2*(x10 + (x21 + x25))) + (4*x17 + 1*(x5 + (x14 + x18)))) + ((2*(x1 + (x21 + x22)) + 4*(x8 + (x23 + x24))) + (2*x1 + (1*(x9 + (x20 + x25)) + 3*(x14 + (x20 + x26))))))) ≤ 70) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 4 = ((((1*(x11 + (x22 + x25)) + 4*(x0 + (x5 + x7))) + (1*(x10 + (x15 + x19)) + 1*(x6 + (x10 + x13)))) + ((3*(x11 + (x16 + x19)) + 1*(x16 + (x22 + x26))) + (4*x12 + 3*(x5 + (x9 + x13))))) + (((3*(x6 + (x15 + x18)) + 2*(x10 + (x21 + x25))) + (4*x17 + 1*(x5 + (x14 + x18)))) + ((2*(x1 + (x21 + x22)) + 4*(x8 + (x23 + x24))) + (2*x1 + (1*(x9 + (x20 + x25)) + 3*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer1leaf16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 0) (a3 : x5 = 0)
    (charge : ((((4*x0 + 1*(x7 + (x11 + x13))) + (1*(x10 + (x15 + x19)) + 1*(x11 + (x16 + x19)))) + ((2*(x11 + (x22 + x25)) + 4*x12) + (3*(x7 + (x16 + x18)) + 3*(x6 + (x10 + x13))))) + (((4*x17 + 1*(x6 + (x15 + x18))) + (2*(x9 + (x14 + x19)) + 2*(x1 + (x21 + x22)))) + ((4*(x8 + (x23 + x24)) + 2*(x15 + (x21 + x26))) + (2*x1 + (2*(x9 + (x20 + x25)) + 2*(x14 + (x20 + x26))))))) ≤ 66) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 0 = ((((4*x0 + 1*(x7 + (x11 + x13))) + (1*(x10 + (x15 + x19)) + 1*(x11 + (x16 + x19)))) + ((2*(x11 + (x22 + x25)) + 4*x12) + (3*(x7 + (x16 + x18)) + 3*(x6 + (x10 + x13))))) + (((4*x17 + 1*(x6 + (x15 + x18))) + (2*(x9 + (x14 + x19)) + 2*(x1 + (x21 + x22)))) + ((4*(x8 + (x23 + x24)) + 2*(x15 + (x21 + x26))) + (2*x1 + (2*(x9 + (x20 + x25)) + 2*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

-- New-link pair masks in variable order: 5 6 9 10 12 17 18 20 24 33 34 36 40 48 65 66 68 72 80 96 129 130 132 136 144 160 192
theorem parent1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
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
    (t0 : (x0 + (x2 + x4)) ≤ 2)
    (t1 : (x1 + (x3 + x4)) ≤ 2)
    (t2 : (x0 + (x5 + x7)) ≤ 2)
    (t3 : (x1 + (x6 + x7)) ≤ 2)
    (t4 : (x2 + (x9 + x12)) ≤ 2)
    (t5 : (x3 + (x10 + x12)) ≤ 2)
    (t6 : (x4 + (x11 + x12)) ≤ 2)
    (t7 : (x5 + (x9 + x13)) ≤ 2)
    (t8 : (x6 + (x10 + x13)) ≤ 2)
    (t9 : (x7 + (x11 + x13)) ≤ 2)
    (t10 : (x8 + (x12 + x13)) ≤ 2)
    (t11 : (x2 + (x14 + x17)) ≤ 2)
    (t12 : (x3 + (x15 + x17)) ≤ 2)
    (t13 : (x4 + (x16 + x17)) ≤ 2)
    (t14 : (x5 + (x14 + x18)) ≤ 2)
    (t15 : (x6 + (x15 + x18)) ≤ 2)
    (t16 : (x7 + (x16 + x18)) ≤ 2)
    (t17 : (x8 + (x17 + x18)) ≤ 2)
    (t18 : (x9 + (x14 + x19)) ≤ 2)
    (t19 : (x10 + (x15 + x19)) ≤ 2)
    (t20 : (x11 + (x16 + x19)) ≤ 2)
    (t21 : (x0 + (x20 + x22)) ≤ 2)
    (t22 : (x1 + (x21 + x22)) ≤ 2)
    (t23 : (x2 + (x20 + x23)) ≤ 2)
    (t24 : (x3 + (x21 + x23)) ≤ 2)
    (t25 : (x5 + (x20 + x24)) ≤ 2)
    (t26 : (x6 + (x21 + x24)) ≤ 2)
    (t27 : (x8 + (x23 + x24)) ≤ 2)
    (t28 : (x9 + (x20 + x25)) ≤ 2)
    (t29 : (x10 + (x21 + x25)) ≤ 2)
    (t30 : (x11 + (x22 + x25)) ≤ 2)
    (t31 : (x14 + (x20 + x26)) ≤ 2)
    (t32 : (x15 + (x21 + x26)) ≤ 2)
    (t33 : (x16 + (x22 + x26)) ≤ 2)
    (t34 : ((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26))))) ≤ 16)
    : False := by
  by_cases z0 : x2 = 1
  ·
    by_cases z1 : x6 = 1
    ·
      by_cases z2 : x9 = 1
      ·
        by_cases z3 : x14 = 1
        ·
          exact layer1leaf1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t26) (Nat.mul_le_mul_left 2 t8)) (Nat.add_le_add (Nat.mul_le_mul_left 1 b3) (Nat.mul_le_mul_left 2 t0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t15) (Nat.mul_le_mul_left 1 b8)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 2 t4)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.mul_le_mul_left 1 t24)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b16) (Nat.mul_le_mul_left 2 t11))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t18) (Nat.mul_le_mul_left 2 t3)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 2 t31)))))
        ·
          have z3n : x14 = 0 := boundedZero b14 z3
          exact layer1leaf2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t24) (Nat.mul_le_mul_left 1 t26)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t0) (Nat.mul_le_mul_left 2 t19))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b26) (Nat.mul_le_mul_left 2 t30)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t4) (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.mul_le_mul_left 3 t17))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t8) (Nat.mul_le_mul_left 1 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t15) (Nat.mul_le_mul_left 2 t20))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 4 t3)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.add_le_add (Nat.mul_le_mul_left 2 t28) (Nat.mul_le_mul_left 2 t33))))))
      ·
        have z2n : x9 = 0 := boundedZero b9 z2
        by_cases z3 : x10 = 1
        ·
          exact layer1leaf3 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t15) (Nat.mul_le_mul_left 1 t26)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t30) (Nat.mul_le_mul_left 2 t0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b5) (Nat.mul_le_mul_left 2 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t8) (Nat.mul_le_mul_left 1 t17)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t20) (Nat.mul_le_mul_left 1 t31)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t11) (Nat.mul_le_mul_left 1 t19))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 2 t3)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t23) (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.mul_le_mul_left 1 t33))))))
        ·
          have z3n : x10 = 0 := boundedZero b10 z3
          exact layer1leaf4 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t33) (Nat.add_le_add (Nat.mul_le_mul_left 2 t0) (Nat.mul_le_mul_left 2 t24))) (Nat.add_le_add (Nat.mul_le_mul_left 2 t15) (Nat.add_le_add (Nat.mul_le_mul_left 2 t10) (Nat.mul_le_mul_left 1 t30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b26) (Nat.add_le_add (Nat.mul_le_mul_left 1 b19) (Nat.mul_le_mul_left 2 t11))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t20) (Nat.mul_le_mul_left 2 t3)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.mul_le_mul_left 1 b25)))))
    ·
      have z1n : x6 = 0 := boundedZero b6 z1
      by_cases z2 : x5 = 1
      ·
        by_cases z3 : x0 = 1
        ·
          exact layer1leaf5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b1) (Nat.mul_le_mul_left 1 t10)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t0) (Nat.add_le_add (Nat.mul_le_mul_left 4 t2) (Nat.mul_le_mul_left 2 t30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t5) (Nat.mul_le_mul_left 2 t20)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t33) (Nat.add_le_add (Nat.mul_le_mul_left 1 t4) (Nat.mul_le_mul_left 3 t7))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t12) (Nat.mul_le_mul_left 1 t17)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t11) (Nat.add_le_add (Nat.mul_le_mul_left 3 t14) (Nat.mul_le_mul_left 2 t27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b19) (Nat.mul_le_mul_left 2 t23)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.add_le_add (Nat.mul_le_mul_left 2 t29) (Nat.mul_le_mul_left 2 t32))))))
        ·
          have z3n : x0 = 0 := boundedZero b0 z3
          exact layer1leaf6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t9) (Nat.mul_le_mul_left 4 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t16) (Nat.mul_le_mul_left 2 b19))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t10) (Nat.mul_le_mul_left 2 t30)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t4) (Nat.add_le_add (Nat.mul_le_mul_left 1 t7) (Nat.mul_le_mul_left 2 t33))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t17) (Nat.mul_le_mul_left 3 t11)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t14) (Nat.mul_le_mul_left 2 t19))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t27) (Nat.mul_le_mul_left 2 t23)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.add_le_add (Nat.mul_le_mul_left 2 t29) (Nat.mul_le_mul_left 2 t32))))))
      ·
        have z2n : x5 = 0 := boundedZero b5 z2
        by_cases z3 : x11 = 1
        ·
          exact layer1leaf7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t30) (Nat.add_le_add (Nat.mul_le_mul_left 2 t0) (Nat.mul_le_mul_left 2 t20))) (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.add_le_add (Nat.mul_le_mul_left 2 t9) (Nat.mul_le_mul_left 2 t12)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.add_le_add (Nat.mul_le_mul_left 2 b18) (Nat.mul_le_mul_left 1 b10))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t22) (Nat.mul_le_mul_left 2 t27)) (Nat.add_le_add (Nat.mul_le_mul_left 1 b1) (Nat.mul_le_mul_left 2 t31)))))
        ·
          have z3n : x11 = 0 := boundedZero b11 z3
          exact layer1leaf8 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b26) (Nat.add_le_add (Nat.mul_le_mul_left 2 t0) (Nat.mul_le_mul_left 1 t19))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t5) (Nat.mul_le_mul_left 1 b25)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t4) (Nat.mul_le_mul_left 2 b13)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t12) (Nat.mul_le_mul_left 1 b19)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t11) (Nat.mul_le_mul_left 2 t16))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.mul_le_mul_left 2 t27)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 1 t31)))))
  ·
    have z0n : x2 = 0 := boundedZero b2 z0
    by_cases z1 : x3 = 1
    ·
      by_cases z2 : x1 = 1
      ·
        by_cases z3 : x5 = 1
        ·
          exact layer1leaf9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t3) (Nat.mul_le_mul_left 2 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 1 b6) (Nat.mul_le_mul_left 1 t2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b8) (Nat.mul_le_mul_left 2 t20)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b25) (Nat.mul_le_mul_left 2 t5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.mul_le_mul_left 2 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t14) (Nat.mul_le_mul_left 2 b26))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t22) (Nat.mul_le_mul_left 1 t27)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t21) (Nat.add_le_add (Nat.mul_le_mul_left 1 t24) (Nat.mul_le_mul_left 1 t25))))))
        ·
          have z3n : x5 = 0 := boundedZero b5 z3
          exact layer1leaf10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b0) (Nat.mul_le_mul_left 4 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t3) (Nat.mul_le_mul_left 4 b13))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t20) (Nat.mul_le_mul_left 4 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.add_le_add (Nat.mul_le_mul_left 2 t16) (Nat.mul_le_mul_left 1 t17))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t12) (Nat.mul_le_mul_left 1 t15)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t18) (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 3 t27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b26) (Nat.mul_le_mul_left 1 t24)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t26) (Nat.add_le_add (Nat.mul_le_mul_left 2 t28) (Nat.mul_le_mul_left 2 t31))))))
      ·
        have z2n : x1 = 0 := boundedZero b1 z2
        by_cases z3 : x5 = 1
        ·
          exact layer1leaf11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t20) (Nat.mul_le_mul_left 2 b6)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t2) (Nat.mul_le_mul_left 2 b8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t33) (Nat.mul_le_mul_left 2 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.mul_le_mul_left 1 b26)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b19) (Nat.mul_le_mul_left 2 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t14) (Nat.mul_le_mul_left 1 t30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b25) (Nat.mul_le_mul_left 2 t24)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.mul_le_mul_left 2 b4)))))
        ·
          have z3n : x5 = 0 := boundedZero b5 z3
          exact layer1leaf12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t9) (Nat.mul_le_mul_left 1 t10)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t29) (Nat.mul_le_mul_left 1 t6))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t27) (Nat.mul_le_mul_left 2 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t16) (Nat.mul_le_mul_left 4 b26)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t13) (Nat.mul_le_mul_left 1 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t15) (Nat.mul_le_mul_left 4 t18))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b25) (Nat.mul_le_mul_left 4 t21)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t24) (Nat.mul_le_mul_left 1 t26)))))
    ·
      have z1n : x3 = 0 := boundedZero b3 z1
      by_cases z2 : x4 = 1
      ·
        by_cases z3 : x5 = 1
        ·
          exact layer1leaf13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b26) (Nat.add_le_add (Nat.mul_le_mul_left 1 t19) (Nat.mul_le_mul_left 2 t2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b25) (Nat.mul_le_mul_left 1 t8)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t6) (Nat.mul_le_mul_left 1 t7)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t15) (Nat.mul_le_mul_left 1 b19)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t13) (Nat.mul_le_mul_left 1 t14))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.mul_le_mul_left 2 t27)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 1 t31)))))
        ·
          have z3n : x5 = 0 := boundedZero b5 z3
          exact layer1leaf14 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 b0) (Nat.mul_le_mul_left 3 t29)) (Nat.add_le_add (Nat.mul_le_mul_left 7 b18) (Nat.add_le_add (Nat.mul_le_mul_left 7 t3) (Nat.mul_le_mul_left 1 t34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t19) (Nat.add_le_add (Nat.mul_le_mul_left 5 t32) (Nat.mul_le_mul_left 1 t16))) (Nat.add_le_add (Nat.mul_le_mul_left 7 t6) (Nat.add_le_add (Nat.mul_le_mul_left 2 t8) (Nat.mul_le_mul_left 5 b13))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b25) (Nat.mul_le_mul_left 1 t10)) (Nat.add_le_add (Nat.mul_le_mul_left 8 t13) (Nat.add_le_add (Nat.mul_le_mul_left 1 b26) (Nat.mul_le_mul_left 6 t18)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t22) (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 5 t21))) (Nat.add_le_add (Nat.mul_le_mul_left 8 t27) (Nat.add_le_add (Nat.mul_le_mul_left 2 t28) (Nat.mul_le_mul_left 2 t31))))))
      ·
        have z2n : x4 = 0 := boundedZero b4 z2
        by_cases z3 : x5 = 1
        ·
          exact layer1leaf15 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t30) (Nat.mul_le_mul_left 4 t2)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t19) (Nat.mul_le_mul_left 1 t8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t20) (Nat.mul_le_mul_left 1 t33)) (Nat.add_le_add (Nat.mul_le_mul_left 4 b12) (Nat.mul_le_mul_left 3 t7)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t15) (Nat.mul_le_mul_left 2 t29)) (Nat.add_le_add (Nat.mul_le_mul_left 4 b17) (Nat.mul_le_mul_left 1 t14))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.mul_le_mul_left 4 t27)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b1) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 3 t31))))))
        ·
          have z3n : x5 = 0 := boundedZero b5 z3
          exact layer1leaf16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b0) (Nat.mul_le_mul_left 1 t9)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t19) (Nat.mul_le_mul_left 1 t20))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 4 b12)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t16) (Nat.mul_le_mul_left 3 t8)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b17) (Nat.mul_le_mul_left 1 t15)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t18) (Nat.mul_le_mul_left 2 t22))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t27) (Nat.mul_le_mul_left 2 t32)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b1) (Nat.add_le_add (Nat.mul_le_mul_left 2 t28) (Nat.mul_le_mul_left 2 t31))))))

#print axioms parent1

theorem classified1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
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
    (t0 : (x0 + (x2 + x4)) ≤ 2)
    (t1 : (x1 + (x3 + x4)) ≤ 2)
    (t2 : (x0 + (x5 + x7)) ≤ 2)
    (t3 : (x1 + (x6 + x7)) ≤ 2)
    (t4 : (x2 + (x9 + x12)) ≤ 2)
    (t5 : (x3 + (x10 + x12)) ≤ 2)
    (t6 : (x4 + (x11 + x12)) ≤ 2)
    (t7 : (x5 + (x9 + x13)) ≤ 2)
    (t8 : (x6 + (x10 + x13)) ≤ 2)
    (t9 : (x7 + (x11 + x13)) ≤ 2)
    (t10 : (x8 + (x12 + x13)) ≤ 2)
    (t11 : (x2 + (x14 + x17)) ≤ 2)
    (t12 : (x3 + (x15 + x17)) ≤ 2)
    (t13 : (x4 + (x16 + x17)) ≤ 2)
    (t14 : (x5 + (x14 + x18)) ≤ 2)
    (t15 : (x6 + (x15 + x18)) ≤ 2)
    (t16 : (x7 + (x16 + x18)) ≤ 2)
    (t17 : (x8 + (x17 + x18)) ≤ 2)
    (t18 : (x9 + (x14 + x19)) ≤ 2)
    (t19 : (x10 + (x15 + x19)) ≤ 2)
    (t20 : (x11 + (x16 + x19)) ≤ 2)
    (t21 : (x0 + (x20 + x22)) ≤ 2)
    (t22 : (x1 + (x21 + x22)) ≤ 2)
    (t23 : (x2 + (x20 + x23)) ≤ 2)
    (t24 : (x3 + (x21 + x23)) ≤ 2)
    (t25 : (x5 + (x20 + x24)) ≤ 2)
    (t26 : (x6 + (x21 + x24)) ≤ 2)
    (t27 : (x8 + (x23 + x24)) ≤ 2)
    (t28 : (x9 + (x20 + x25)) ≤ 2)
    (t29 : (x10 + (x21 + x25)) ≤ 2)
    (t30 : (x11 + (x22 + x25)) ≤ 2)
    (t31 : (x14 + (x20 + x26)) ≤ 2)
    (t32 : (x15 + (x21 + x26)) ≤ 2)
    (t33 : (x16 + (x22 + x26)) ≤ 2)
    : 17 ≤ ((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26))))) := by
  by_contra noMember
  have neg0 : ¬ (17 ≤ ((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26)))))) := fun h => noMember h
  have omit0 : ((((x0 + x1) + (x4 + x7)) + ((x9 + x10) + (x12 + x13))) + (((x14 + x15) + (x17 + x18)) + ((x22 + x23) + (x24 + (x25 + x26))))) ≤ 16 := by omega
  exact parent1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 omit0

#print axioms classified1

private theorem layer2leaf1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 1) (a2 : x22 = 1)
    (charge : ((((1*(x3 + (x6 + x8)) + 1*(x8 + (x17 + x18))) + (2*(x0 + (x14 + x16)) + (3*(x3 + (x10 + x12)) + 1*(x12 + (x17 + x19))))) + ((2*(x0 + (x2 + x4)) + 2*(x2 + (x5 + x8))) + (2*x13 + (2*(x5 + (x9 + x13)) + 2*(x1 + (x15 + x16)))))) + (((3*(x6 + (x15 + x18)) + 2*(x15 + (x21 + x26))) + (1*(x10 + (x15 + x19)) + (2*(x9 + (x14 + x19)) + 4*(x0 + (x20 + x22))))) + ((2*(x1 + (x21 + x22)) + 2*(x4 + (x22 + x23))) + (4*(x7 + (x22 + x24)) + (4*(x11 + (x22 + x25)) + 2*(x17 + (x23 + x26))))))) ≤ 86) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 20 = ((((1*(x3 + (x6 + x8)) + 1*(x8 + (x17 + x18))) + (2*(x0 + (x14 + x16)) + (3*(x3 + (x10 + x12)) + 1*(x12 + (x17 + x19))))) + ((2*(x0 + (x2 + x4)) + 2*(x2 + (x5 + x8))) + (2*x13 + (2*(x5 + (x9 + x13)) + 2*(x1 + (x15 + x16)))))) + (((3*(x6 + (x15 + x18)) + 2*(x15 + (x21 + x26))) + (1*(x10 + (x15 + x19)) + (2*(x9 + (x14 + x19)) + 4*(x0 + (x20 + x22))))) + ((2*(x1 + (x21 + x22)) + 2*(x4 + (x22 + x23))) + (4*(x7 + (x22 + x24)) + (4*(x11 + (x22 + x25)) + 2*(x17 + (x23 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 1) (a2 : x22 = 0) (a3 : x2 = 1) (a4 : x5 = 1)
    (charge : ((((1*(x6 + (x15 + x18)) + 4*x3) + (4*(x0 + (x2 + x4)) + 4*(x7 + (x11 + x13)))) + ((4*(x10 + (x15 + x19)) + 4*(x2 + (x5 + x8))) + (1*(x15 + (x21 + x26)) + 2*(x17 + (x23 + x26))))) + (((2*(x2 + (x9 + x12)) + 4*(x1 + (x15 + x16))) + (2*x17 + 3*(x5 + (x14 + x18)))) + ((3*(x6 + (x21 + x24)) + 2*(x12 + (x23 + x25))) + (1*(x5 + (x20 + x24)) + (2*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26))))))) ≤ 82) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 16 = ((((1*(x6 + (x15 + x18)) + 4*x3) + (4*(x0 + (x2 + x4)) + 4*(x7 + (x11 + x13)))) + ((4*(x10 + (x15 + x19)) + 4*(x2 + (x5 + x8))) + (1*(x15 + (x21 + x26)) + 2*(x17 + (x23 + x26))))) + (((2*(x2 + (x9 + x12)) + 4*(x1 + (x15 + x16))) + (2*x17 + 3*(x5 + (x14 + x18)))) + ((3*(x6 + (x21 + x24)) + 2*(x12 + (x23 + x25))) + (1*(x5 + (x20 + x24)) + (2*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 1) (a2 : x22 = 0) (a3 : x2 = 1) (a4 : x5 = 0)
    (charge : (((4*x3 + (1*(x10 + (x15 + x19)) + 4*(x0 + (x2 + x4)))) + ((4*(x7 + (x11 + x13)) + 1*(x15 + (x21 + x26))) + (2*(x2 + (x9 + x12)) + 2*(x12 + (x17 + x19))))) + (((4*(x1 + (x15 + x16)) + 2*x17) + (4*(x6 + (x15 + x18)) + 1*(x9 + (x14 + x19)))) + ((3*(x10 + (x21 + x25)) + 4*(x8 + (x23 + x24))) + (1*(x9 + (x20 + x25)) + 3*(x14 + (x20 + x26)))))) ≤ 74) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 8 = (((4*x3 + (1*(x10 + (x15 + x19)) + 4*(x0 + (x2 + x4)))) + ((4*(x7 + (x11 + x13)) + 1*(x15 + (x21 + x26))) + (2*(x2 + (x9 + x12)) + 2*(x12 + (x17 + x19))))) + (((4*(x1 + (x15 + x16)) + 2*x17) + (4*(x6 + (x15 + x18)) + 1*(x9 + (x14 + x19)))) + ((3*(x10 + (x21 + x25)) + 4*(x8 + (x23 + x24))) + (1*(x9 + (x20 + x25)) + 3*(x14 + (x20 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 1) (a2 : x22 = 0) (a3 : x2 = 0) (a4 : x25 = 1)
    (charge : ((((7*(x8 + (x17 + x18)) + 2*(x8 + (x23 + x24))) + (3*(x4 + (x16 + x17)) + 10*(x0 + (x14 + x16)))) + ((12*(x10 + (x15 + x19)) + 11*(x1 + (x3 + x4))) + (5*(x3 + (x6 + x8)) + (4*x17 + 14*(x7 + (x11 + x13)))))) + (((2*((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26))))) + 2*(x5 + (x9 + x13))) + (3*(x1 + (x15 + x16)) + (9*(x6 + (x15 + x18)) + 14*(x15 + (x21 + x26))))) + ((4*(x9 + (x14 + x19)) + 8*(x9 + (x20 + x25))) + (2*(x10 + (x21 + x25)) + (14*(x12 + (x23 + x25)) + 12*(x5 + (x20 + x24))))))) ≤ 300) : False := by
  have identity : 16*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 4*x20 + 34 = ((((7*(x8 + (x17 + x18)) + 2*(x8 + (x23 + x24))) + (3*(x4 + (x16 + x17)) + 10*(x0 + (x14 + x16)))) + ((12*(x10 + (x15 + x19)) + 11*(x1 + (x3 + x4))) + (5*(x3 + (x6 + x8)) + (4*x17 + 14*(x7 + (x11 + x13)))))) + (((2*((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26))))) + 2*(x5 + (x9 + x13))) + (3*(x1 + (x15 + x16)) + (9*(x6 + (x15 + x18)) + 14*(x15 + (x21 + x26))))) + ((4*(x9 + (x14 + x19)) + 8*(x9 + (x20 + x25))) + (2*(x10 + (x21 + x25)) + (14*(x12 + (x23 + x25)) + 12*(x5 + (x20 + x24))))))) + 4 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 1) (a2 : x22 = 0) (a3 : x2 = 0) (a4 : x25 = 0)
    (charge : ((((1*(x8 + (x17 + x18)) + 3*(x3 + (x10 + x12))) + (1*(x4 + (x16 + x17)) + 1*(x17 + (x23 + x26)))) + ((2*(x10 + (x15 + x19)) + 3*(x1 + (x3 + x4))) + (1*x4 + (3*(x0 + (x14 + x16)) + 5*(x7 + (x11 + x13)))))) + (((2*(x5 + (x20 + x24)) + 3*(x5 + (x9 + x13))) + (2*(x1 + (x15 + x16)) + (5*(x6 + (x15 + x18)) + 2*(x12 + (x17 + x19))))) + ((2*(x9 + (x14 + x19)) + 3*x20) + (4*(x8 + (x23 + x24)) + (1*((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23))))) + 5*(x15 + (x21 + x26))))))) ≤ 108) : False := by
  have identity : 6*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 2*x13 + 9 = ((((1*(x8 + (x17 + x18)) + 3*(x3 + (x10 + x12))) + (1*(x4 + (x16 + x17)) + 1*(x17 + (x23 + x26)))) + ((2*(x10 + (x15 + x19)) + 3*(x1 + (x3 + x4))) + (1*x4 + (3*(x0 + (x14 + x16)) + 5*(x7 + (x11 + x13)))))) + (((2*(x5 + (x20 + x24)) + 3*(x5 + (x9 + x13))) + (2*(x1 + (x15 + x16)) + (5*(x6 + (x15 + x18)) + 2*(x12 + (x17 + x19))))) + ((2*(x9 + (x14 + x19)) + 3*x20) + (4*(x8 + (x23 + x24)) + (1*((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23))))) + 5*(x15 + (x21 + x26))))))) + 2 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 0) (a2 : x1 = 1)
    (charge : ((((3*(x7 + (x11 + x13)) + 4*(x1 + (x3 + x4))) + (4*(x10 + (x15 + x19)) + (2*(x12 + (x23 + x25)) + 2*(x2 + (x5 + x8))))) + ((1*(x8 + (x23 + x24)) + 1*(x17 + (x23 + x26))) + (2*(x2 + (x9 + x12)) + (1*(x5 + (x9 + x13)) + 2*(x6 + (x15 + x18)))))) + (((4*(x1 + (x15 + x16)) + 2*x17) + (1*(x5 + (x14 + x18)) + (2*(x6 + (x21 + x24)) + 1*(x11 + (x22 + x25))))) + ((2*(x1 + (x21 + x22)) + 1*(x7 + (x22 + x24))) + (1*(x8 + (x17 + x18)) + (1*(x9 + (x20 + x25)) + 3*(x14 + (x20 + x26))))))) ≤ 78) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 12 = ((((3*(x7 + (x11 + x13)) + 4*(x1 + (x3 + x4))) + (4*(x10 + (x15 + x19)) + (2*(x12 + (x23 + x25)) + 2*(x2 + (x5 + x8))))) + ((1*(x8 + (x23 + x24)) + 1*(x17 + (x23 + x26))) + (2*(x2 + (x9 + x12)) + (1*(x5 + (x9 + x13)) + 2*(x6 + (x15 + x18)))))) + (((4*(x1 + (x15 + x16)) + 2*x17) + (1*(x5 + (x14 + x18)) + (2*(x6 + (x21 + x24)) + 1*(x11 + (x22 + x25))))) + ((2*(x1 + (x21 + x22)) + 1*(x7 + (x22 + x24))) + (1*(x8 + (x17 + x18)) + (1*(x9 + (x20 + x25)) + 3*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf7 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 0) (a2 : x1 = 0) (a3 : x5 = 1)
    (charge : ((((1*(x15 + (x21 + x26)) + 1*x3) + (1*(x10 + (x15 + x19)) + 1*(x11 + (x16 + x19)))) + ((2*(x2 + (x5 + x8)) + 1*(x3 + (x10 + x12))) + (1*(x7 + (x11 + x13)) + (1*(x5 + (x9 + x13)) + 1*(x6 + (x15 + x18)))))) + (((1*(x12 + (x23 + x25)) + 1*(x4 + (x16 + x17))) + (1*(x5 + (x14 + x18)) + 1*x17)) + ((1*(x6 + (x21 + x24)) + 1*(x7 + (x22 + x24))) + (1*(x4 + (x22 + x23)) + (1*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26))))))) ≤ 36) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 3 = ((((1*(x15 + (x21 + x26)) + 1*x3) + (1*(x10 + (x15 + x19)) + 1*(x11 + (x16 + x19)))) + ((2*(x2 + (x5 + x8)) + 1*(x3 + (x10 + x12))) + (1*(x7 + (x11 + x13)) + (1*(x5 + (x9 + x13)) + 1*(x6 + (x15 + x18)))))) + (((1*(x12 + (x23 + x25)) + 1*(x4 + (x16 + x17))) + (1*(x5 + (x14 + x18)) + 1*x17)) + ((1*(x6 + (x21 + x24)) + 1*(x7 + (x22 + x24))) + (1*(x4 + (x22 + x23)) + (1*(x9 + (x20 + x25)) + 1*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf8 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 1) (a1 : x0 = 0) (a2 : x1 = 0) (a3 : x5 = 0)
    (charge : ((((2*x2 + 2*(x12 + (x17 + x19))) + (2*(x8 + (x17 + x18)) + (4*(x7 + (x11 + x13)) + 1*(x10 + (x15 + x19))))) + ((2*(x3 + (x6 + x8)) + 1*(x15 + (x21 + x26))) + (4*(x11 + (x16 + x19)) + (4*x13 + 6*(x2 + (x9 + x12)))))) + (((6*x3 + 4*(x8 + (x23 + x24))) + (4*(x4 + (x16 + x17)) + (6*(x6 + (x15 + x18)) + 1*(x9 + (x14 + x19))))) + ((7*(x10 + (x21 + x25)) + 4*(x7 + (x22 + x24))) + (4*(x4 + (x22 + x23)) + (1*(x9 + (x20 + x25)) + 7*(x14 + (x20 + x26))))))) ≤ 132) : False := by
  have identity : 8*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 0 = ((((2*x2 + 2*(x12 + (x17 + x19))) + (2*(x8 + (x17 + x18)) + (4*(x7 + (x11 + x13)) + 1*(x10 + (x15 + x19))))) + ((2*(x3 + (x6 + x8)) + 1*(x15 + (x21 + x26))) + (4*(x11 + (x16 + x19)) + (4*x13 + 6*(x2 + (x9 + x12)))))) + (((6*x3 + 4*(x8 + (x23 + x24))) + (4*(x4 + (x16 + x17)) + (6*(x6 + (x15 + x18)) + 1*(x9 + (x14 + x19))))) + ((7*(x10 + (x21 + x25)) + 4*(x7 + (x22 + x24))) + (4*(x4 + (x22 + x23)) + (1*(x9 + (x20 + x25)) + 7*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 0) (a1 : x14 = 1) (a2 : x0 = 1)
    (charge : ((((2*(x3 + (x10 + x12)) + 2*(x3 + (x6 + x8))) + (1*(x10 + (x21 + x25)) + 4*(x0 + (x2 + x4)))) + ((2*(x12 + (x23 + x25)) + 1*(x6 + (x21 + x24))) + (3*(x7 + (x11 + x13)) + (2*(x8 + (x23 + x24)) + 4*(x0 + (x14 + x16)))))) + (((4*x17 + 4*(x5 + (x14 + x18))) + (4*(x9 + (x14 + x19)) + 2*(x1 + (x21 + x22)))) + ((2*x1 + 1*(x7 + (x22 + x24))) + (1*(x11 + (x22 + x25)) + (1*(x6 + (x10 + x13)) + 4*(x14 + (x20 + x26))))))) ≤ 82) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 16 = ((((2*(x3 + (x10 + x12)) + 2*(x3 + (x6 + x8))) + (1*(x10 + (x21 + x25)) + 4*(x0 + (x2 + x4)))) + ((2*(x12 + (x23 + x25)) + 1*(x6 + (x21 + x24))) + (3*(x7 + (x11 + x13)) + (2*(x8 + (x23 + x24)) + 4*(x0 + (x14 + x16)))))) + (((4*x17 + 4*(x5 + (x14 + x18))) + (4*(x9 + (x14 + x19)) + 2*(x1 + (x21 + x22)))) + ((2*x1 + 1*(x7 + (x22 + x24))) + (1*(x11 + (x22 + x25)) + (1*(x6 + (x10 + x13)) + 4*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 0) (a1 : x14 = 1) (a2 : x0 = 0)
    (charge : ((((1*(x11 + (x22 + x25)) + 1*(x6 + (x10 + x13))) + (2*(x3 + (x10 + x12)) + 1*(x6 + (x21 + x24)))) + ((2*(x8 + (x23 + x24)) + 3*(x7 + (x11 + x13))) + (1*(x10 + (x21 + x25)) + 4*x2))) + (((2*(x12 + (x23 + x25)) + 4*(x4 + (x16 + x17))) + (4*(x5 + (x14 + x18)) + 4*(x9 + (x14 + x19)))) + ((2*x1 + 1*(x7 + (x22 + x24))) + (2*(x1 + (x21 + x22)) + (2*(x3 + (x6 + x8)) + 4*(x14 + (x20 + x26))))))) ≤ 74) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 8 = ((((1*(x11 + (x22 + x25)) + 1*(x6 + (x10 + x13))) + (2*(x3 + (x10 + x12)) + 1*(x6 + (x21 + x24)))) + ((2*(x8 + (x23 + x24)) + 3*(x7 + (x11 + x13))) + (1*(x10 + (x21 + x25)) + 4*x2))) + (((2*(x12 + (x23 + x25)) + 4*(x4 + (x16 + x17))) + (4*(x5 + (x14 + x18)) + 4*(x9 + (x14 + x19)))) + ((2*x1 + 1*(x7 + (x22 + x24))) + (2*(x1 + (x21 + x22)) + (2*(x3 + (x6 + x8)) + 4*(x14 + (x20 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 0) (a1 : x14 = 0) (a2 : x22 = 1)
    (charge : ((((2*(x17 + (x23 + x26)) + 2*(x3 + (x6 + x8))) + (2*(x6 + (x10 + x13)) + 2*(x3 + (x10 + x12)))) + ((1*(x0 + (x2 + x4)) + 3*(x7 + (x22 + x24))) + (4*(x11 + (x22 + x25)) + (1*(x2 + (x5 + x8)) + 4*x19)))) + (((2*(x2 + (x9 + x12)) + 2*(x5 + (x9 + x13))) + (1*(x8 + (x17 + x18)) + (1*(x4 + (x16 + x17)) + 3*(x7 + (x16 + x18))))) + ((3*(x0 + (x20 + x22)) + 4*(x1 + (x21 + x22))) + (2*(x4 + (x22 + x23)) + (1*(x5 + (x20 + x24)) + 2*x26))))) ≤ 78) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 2*x7 + 12 = ((((2*(x17 + (x23 + x26)) + 2*(x3 + (x6 + x8))) + (2*(x6 + (x10 + x13)) + 2*(x3 + (x10 + x12)))) + ((1*(x0 + (x2 + x4)) + 3*(x7 + (x22 + x24))) + (4*(x11 + (x22 + x25)) + (1*(x2 + (x5 + x8)) + 4*x19)))) + (((2*(x2 + (x9 + x12)) + 2*(x5 + (x9 + x13))) + (1*(x8 + (x17 + x18)) + (1*(x4 + (x16 + x17)) + 3*(x7 + (x16 + x18))))) + ((3*(x0 + (x20 + x22)) + 4*(x1 + (x21 + x22))) + (2*(x4 + (x22 + x23)) + (1*(x5 + (x20 + x24)) + 2*x26))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer2leaf12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x15 = 0) (a1 : x14 = 0) (a2 : x22 = 0)
    (charge : ((((22*x0 + 16*(x3 + (x10 + x12))) + (15*(x6 + (x10 + x13)) + (14*x1 + 14*(x0 + (x2 + x4))))) + ((3*(x12 + (x23 + x25)) + (22*(x1 + (x3 + x4)) + 12*(x8 + (x23 + x24)))) + (24*(x2 + (x5 + x8)) + (17*x18 + 17*(x7 + (x11 + x13)))))) + (((17*(x12 + (x17 + x19)) + (15*x26 + 6*(x5 + (x9 + x13)))) + (2*((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26))))) + (19*(x7 + (x16 + x18)) + 19*(x11 + (x16 + x19))))) + ((21*(x6 + (x21 + x24)) + (11*x21 + 5*(x10 + (x21 + x25)))) + (6*(x5 + (x20 + x24)) + (30*(x9 + (x20 + x25)) + 21*(x17 + (x23 + x26))))))) ≤ 645) : False := by
  have identity : 38*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + (1*x21 + 1*x24) + 0 = ((((22*x0 + 16*(x3 + (x10 + x12))) + (15*(x6 + (x10 + x13)) + (14*x1 + 14*(x0 + (x2 + x4))))) + ((3*(x12 + (x23 + x25)) + (22*(x1 + (x3 + x4)) + 12*(x8 + (x23 + x24)))) + (24*(x2 + (x5 + x8)) + (17*x18 + 17*(x7 + (x11 + x13)))))) + (((17*(x12 + (x17 + x19)) + (15*x26 + 6*(x5 + (x9 + x13)))) + (2*((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26))))) + (19*(x7 + (x16 + x18)) + 19*(x11 + (x16 + x19))))) + ((21*(x6 + (x21 + x24)) + (11*x21 + 5*(x10 + (x21 + x25)))) + (6*(x5 + (x20 + x24)) + (30*(x9 + (x20 + x25)) + 21*(x17 + (x23 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

-- New-link pair masks in variable order: 5 6 9 10 12 17 18 20 24 33 34 36 40 48 65 66 68 72 80 96 129 130 132 136 144 160 192
theorem parent2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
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
    (t0 : (x0 + (x2 + x4)) ≤ 2)
    (t1 : (x1 + (x3 + x4)) ≤ 2)
    (t2 : (x2 + (x5 + x8)) ≤ 2)
    (t3 : (x3 + (x6 + x8)) ≤ 2)
    (t4 : (x2 + (x9 + x12)) ≤ 2)
    (t5 : (x3 + (x10 + x12)) ≤ 2)
    (t6 : (x5 + (x9 + x13)) ≤ 2)
    (t7 : (x6 + (x10 + x13)) ≤ 2)
    (t8 : (x7 + (x11 + x13)) ≤ 2)
    (t9 : (x0 + (x14 + x16)) ≤ 2)
    (t10 : (x1 + (x15 + x16)) ≤ 2)
    (t11 : (x4 + (x16 + x17)) ≤ 2)
    (t12 : (x5 + (x14 + x18)) ≤ 2)
    (t13 : (x6 + (x15 + x18)) ≤ 2)
    (t14 : (x7 + (x16 + x18)) ≤ 2)
    (t15 : (x8 + (x17 + x18)) ≤ 2)
    (t16 : (x9 + (x14 + x19)) ≤ 2)
    (t17 : (x10 + (x15 + x19)) ≤ 2)
    (t18 : (x11 + (x16 + x19)) ≤ 2)
    (t19 : (x12 + (x17 + x19)) ≤ 2)
    (t20 : (x0 + (x20 + x22)) ≤ 2)
    (t21 : (x1 + (x21 + x22)) ≤ 2)
    (t22 : (x4 + (x22 + x23)) ≤ 2)
    (t23 : (x5 + (x20 + x24)) ≤ 2)
    (t24 : (x6 + (x21 + x24)) ≤ 2)
    (t25 : (x7 + (x22 + x24)) ≤ 2)
    (t26 : (x8 + (x23 + x24)) ≤ 2)
    (t27 : (x9 + (x20 + x25)) ≤ 2)
    (t28 : (x10 + (x21 + x25)) ≤ 2)
    (t29 : (x11 + (x22 + x25)) ≤ 2)
    (t30 : (x12 + (x23 + x25)) ≤ 2)
    (t31 : (x14 + (x20 + x26)) ≤ 2)
    (t32 : (x15 + (x21 + x26)) ≤ 2)
    (t33 : (x17 + (x23 + x26)) ≤ 2)
    (t34 : ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23))))) ≤ 16)
    (t35 : ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26))))) ≤ 16)
    (t36 : ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26))))) ≤ 16)
    : False := by
  by_cases z0 : x15 = 1
  ·
    by_cases z1 : x0 = 1
    ·
      by_cases z2 : x22 = 1
      ·
        exact layer2leaf1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t3) (Nat.mul_le_mul_left 1 t15)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t9) (Nat.add_le_add (Nat.mul_le_mul_left 3 t5) (Nat.mul_le_mul_left 1 t19)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t0) (Nat.mul_le_mul_left 2 t2)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b13) (Nat.add_le_add (Nat.mul_le_mul_left 2 t6) (Nat.mul_le_mul_left 2 t10))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t13) (Nat.mul_le_mul_left 2 t32)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t17) (Nat.add_le_add (Nat.mul_le_mul_left 2 t16) (Nat.mul_le_mul_left 4 t20)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t21) (Nat.mul_le_mul_left 2 t22)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t25) (Nat.add_le_add (Nat.mul_le_mul_left 4 t29) (Nat.mul_le_mul_left 2 t33))))))
      ·
        have z2n : x22 = 0 := boundedZero b22 z2
        by_cases z3 : x2 = 1
        ·
          by_cases z4 : x5 = 1
          ·
            exact layer2leaf2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3 z4 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t13) (Nat.mul_le_mul_left 4 b3)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t0) (Nat.mul_le_mul_left 4 t8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t17) (Nat.mul_le_mul_left 4 t2)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t32) (Nat.mul_le_mul_left 2 t33)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.mul_le_mul_left 4 t10)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b17) (Nat.mul_le_mul_left 3 t12))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t24) (Nat.mul_le_mul_left 2 t30)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t23) (Nat.add_le_add (Nat.mul_le_mul_left 2 t27) (Nat.mul_le_mul_left 1 t31))))))
          ·
            have z4n : x5 = 0 := boundedZero b5 z4
            exact layer2leaf3 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3 z4n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b3) (Nat.add_le_add (Nat.mul_le_mul_left 1 t17) (Nat.mul_le_mul_left 4 t0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t8) (Nat.mul_le_mul_left 1 t32)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.mul_le_mul_left 2 t19)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t10) (Nat.mul_le_mul_left 2 b17)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t13) (Nat.mul_le_mul_left 1 t16))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t28) (Nat.mul_le_mul_left 4 t26)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 3 t31)))))
        ·
          have z3n : x2 = 0 := boundedZero b2 z3
          by_cases z4 : x25 = 1
          ·
            exact layer2leaf4 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3n z4 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 t15) (Nat.mul_le_mul_left 2 t26)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t11) (Nat.mul_le_mul_left 10 t9))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 t17) (Nat.mul_le_mul_left 11 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 5 t3) (Nat.add_le_add (Nat.mul_le_mul_left 4 b17) (Nat.mul_le_mul_left 14 t8))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t35) (Nat.mul_le_mul_left 2 t6)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t10) (Nat.add_le_add (Nat.mul_le_mul_left 9 t13) (Nat.mul_le_mul_left 14 t32)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t16) (Nat.mul_le_mul_left 8 t27)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t28) (Nat.add_le_add (Nat.mul_le_mul_left 14 t30) (Nat.mul_le_mul_left 12 t23))))))
          ·
            have z4n : x25 = 0 := boundedZero b25 z4
            exact layer2leaf5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3n z4n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t15) (Nat.mul_le_mul_left 3 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t11) (Nat.mul_le_mul_left 1 t33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t17) (Nat.mul_le_mul_left 3 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 1 b4) (Nat.add_le_add (Nat.mul_le_mul_left 3 t9) (Nat.mul_le_mul_left 5 t8))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t23) (Nat.mul_le_mul_left 3 t6)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t10) (Nat.add_le_add (Nat.mul_le_mul_left 5 t13) (Nat.mul_le_mul_left 2 t19)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t16) (Nat.mul_le_mul_left 3 b20)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t26) (Nat.add_le_add (Nat.mul_le_mul_left 1 t34) (Nat.mul_le_mul_left 5 t32))))))
    ·
      have z1n : x0 = 0 := boundedZero b0 z1
      by_cases z2 : x1 = 1
      ·
        exact layer2leaf6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t8) (Nat.mul_le_mul_left 4 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t17) (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 2 t2)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t26) (Nat.mul_le_mul_left 1 t33)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.add_le_add (Nat.mul_le_mul_left 1 t6) (Nat.mul_le_mul_left 2 t13))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t10) (Nat.mul_le_mul_left 2 b17)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t12) (Nat.add_le_add (Nat.mul_le_mul_left 2 t24) (Nat.mul_le_mul_left 1 t29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t21) (Nat.mul_le_mul_left 1 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t15) (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 3 t31))))))
      ·
        have z2n : x1 = 0 := boundedZero b1 z2
        by_cases z3 : x5 = 1
        ·
          exact layer2leaf7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t32) (Nat.mul_le_mul_left 1 b3)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t17) (Nat.mul_le_mul_left 1 t18))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t2) (Nat.mul_le_mul_left 1 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t8) (Nat.add_le_add (Nat.mul_le_mul_left 1 t6) (Nat.mul_le_mul_left 1 t13))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t30) (Nat.mul_le_mul_left 1 t11)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t12) (Nat.mul_le_mul_left 1 b17))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t24) (Nat.mul_le_mul_left 1 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t22) (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 1 t31))))))
        ·
          have z3n : x5 = 0 := boundedZero b5 z3
          exact layer2leaf8 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b2) (Nat.mul_le_mul_left 2 t19)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t15) (Nat.add_le_add (Nat.mul_le_mul_left 4 t8) (Nat.mul_le_mul_left 1 t17)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t3) (Nat.mul_le_mul_left 1 t32)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t18) (Nat.add_le_add (Nat.mul_le_mul_left 4 b13) (Nat.mul_le_mul_left 6 t4))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 b3) (Nat.mul_le_mul_left 4 t26)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t11) (Nat.add_le_add (Nat.mul_le_mul_left 6 t13) (Nat.mul_le_mul_left 1 t16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 t28) (Nat.mul_le_mul_left 4 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t22) (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 7 t31))))))
  ·
    have z0n : x15 = 0 := boundedZero b15 z0
    by_cases z1 : x14 = 1
    ·
      by_cases z2 : x0 = 1
      ·
        exact layer2leaf9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t5) (Nat.mul_le_mul_left 2 t3)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 4 t0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 1 t24)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t8) (Nat.add_le_add (Nat.mul_le_mul_left 2 t26) (Nat.mul_le_mul_left 4 t9))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b17) (Nat.mul_le_mul_left 4 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t16) (Nat.mul_le_mul_left 2 t21))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b1) (Nat.mul_le_mul_left 1 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.add_le_add (Nat.mul_le_mul_left 1 t7) (Nat.mul_le_mul_left 4 t31))))))
      ·
        have z2n : x0 = 0 := boundedZero b0 z2
        exact layer2leaf10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.mul_le_mul_left 1 t7)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t5) (Nat.mul_le_mul_left 1 t24))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t26) (Nat.mul_le_mul_left 3 t8)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 4 b2)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t30) (Nat.mul_le_mul_left 4 t11)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t12) (Nat.mul_le_mul_left 4 t16))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b1) (Nat.mul_le_mul_left 1 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t21) (Nat.add_le_add (Nat.mul_le_mul_left 2 t3) (Nat.mul_le_mul_left 4 t31))))))
    ·
      have z1n : x14 = 0 := boundedZero b14 z1
      by_cases z2 : x22 = 1
      ·
        exact layer2leaf11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t33) (Nat.mul_le_mul_left 2 t3)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.mul_le_mul_left 2 t5))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t0) (Nat.mul_le_mul_left 3 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t29) (Nat.add_le_add (Nat.mul_le_mul_left 1 t2) (Nat.mul_le_mul_left 4 b19))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.mul_le_mul_left 2 t6)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t15) (Nat.add_le_add (Nat.mul_le_mul_left 1 t11) (Nat.mul_le_mul_left 3 t14)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t20) (Nat.mul_le_mul_left 4 t21)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.add_le_add (Nat.mul_le_mul_left 1 t23) (Nat.mul_le_mul_left 2 b26))))))
      ·
        have z2n : x22 = 0 := boundedZero b22 z2
        exact layer2leaf12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 b0) (Nat.mul_le_mul_left 16 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 15 t7) (Nat.add_le_add (Nat.mul_le_mul_left 14 b1) (Nat.mul_le_mul_left 14 t0)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t30) (Nat.add_le_add (Nat.mul_le_mul_left 22 t1) (Nat.mul_le_mul_left 12 t26))) (Nat.add_le_add (Nat.mul_le_mul_left 24 t2) (Nat.add_le_add (Nat.mul_le_mul_left 17 b18) (Nat.mul_le_mul_left 17 t8))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 t19) (Nat.add_le_add (Nat.mul_le_mul_left 15 b26) (Nat.mul_le_mul_left 6 t6))) (Nat.add_le_add (Nat.mul_le_mul_left 2 t36) (Nat.add_le_add (Nat.mul_le_mul_left 19 t14) (Nat.mul_le_mul_left 19 t18)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 t24) (Nat.add_le_add (Nat.mul_le_mul_left 11 b21) (Nat.mul_le_mul_left 5 t28))) (Nat.add_le_add (Nat.mul_le_mul_left 6 t23) (Nat.add_le_add (Nat.mul_le_mul_left 30 t27) (Nat.mul_le_mul_left 21 t33))))))

#print axioms parent2

theorem classified2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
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
    (t0 : (x0 + (x2 + x4)) ≤ 2)
    (t1 : (x1 + (x3 + x4)) ≤ 2)
    (t2 : (x2 + (x5 + x8)) ≤ 2)
    (t3 : (x3 + (x6 + x8)) ≤ 2)
    (t4 : (x2 + (x9 + x12)) ≤ 2)
    (t5 : (x3 + (x10 + x12)) ≤ 2)
    (t6 : (x5 + (x9 + x13)) ≤ 2)
    (t7 : (x6 + (x10 + x13)) ≤ 2)
    (t8 : (x7 + (x11 + x13)) ≤ 2)
    (t9 : (x0 + (x14 + x16)) ≤ 2)
    (t10 : (x1 + (x15 + x16)) ≤ 2)
    (t11 : (x4 + (x16 + x17)) ≤ 2)
    (t12 : (x5 + (x14 + x18)) ≤ 2)
    (t13 : (x6 + (x15 + x18)) ≤ 2)
    (t14 : (x7 + (x16 + x18)) ≤ 2)
    (t15 : (x8 + (x17 + x18)) ≤ 2)
    (t16 : (x9 + (x14 + x19)) ≤ 2)
    (t17 : (x10 + (x15 + x19)) ≤ 2)
    (t18 : (x11 + (x16 + x19)) ≤ 2)
    (t19 : (x12 + (x17 + x19)) ≤ 2)
    (t20 : (x0 + (x20 + x22)) ≤ 2)
    (t21 : (x1 + (x21 + x22)) ≤ 2)
    (t22 : (x4 + (x22 + x23)) ≤ 2)
    (t23 : (x5 + (x20 + x24)) ≤ 2)
    (t24 : (x6 + (x21 + x24)) ≤ 2)
    (t25 : (x7 + (x22 + x24)) ≤ 2)
    (t26 : (x8 + (x23 + x24)) ≤ 2)
    (t27 : (x9 + (x20 + x25)) ≤ 2)
    (t28 : (x10 + (x21 + x25)) ≤ 2)
    (t29 : (x11 + (x22 + x25)) ≤ 2)
    (t30 : (x12 + (x23 + x25)) ≤ 2)
    (t31 : (x14 + (x20 + x26)) ≤ 2)
    (t32 : (x15 + (x21 + x26)) ≤ 2)
    (t33 : (x17 + (x23 + x26)) ≤ 2)
    : 17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23))))) ∨ 17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26))))) ∨ 17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26))))) := by
  by_contra noMember
  have neg0 : ¬ (17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23)))))) := fun h => noMember (Or.inl h)
  have omit0 : ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x20 + (x21 + x23))))) ≤ 16 := by omega
  have neg1 : ¬ (17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26)))))) := fun h => noMember (Or.inr (Or.inl h))
  have omit1 : ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x14)) + ((x15 + x17) + (x24 + (x25 + x26))))) ≤ 16 := by omega
  have neg2 : ¬ (17 ≤ ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26)))))) := fun h => noMember (Or.inr (Or.inr h))
  have omit2 : ((((x0 + x1) + (x4 + x5)) + ((x6 + x7) + (x8 + x9))) + (((x10 + x11) + (x12 + x18)) + ((x19 + x20) + (x21 + (x23 + x26))))) ≤ 16 := by omega
  exact parent2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 omit0 omit1 omit2

#print axioms classified2

private theorem layer3leaf1 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 1) (a2 : x14 = 1) (a3 : x20 = 1)
    (charge : ((((2*(x1 + (x15 + x16)) + 2*(x4 + (x11 + x12))) + (2*x7 + 2*(x2 + (x5 + x8)))) + ((2*x3 + 1*x26) + (2*(x6 + (x10 + x13)) + 2*(x2 + (x14 + x17))))) + (((2*(x5 + (x14 + x18)) + 1*(x9 + (x14 + x19))) + (2*x21 + 2*(x0 + (x20 + x22)))) + ((2*(x2 + (x20 + x23)) + 2*(x5 + (x20 + x24))) + (1*(x9 + (x20 + x25)) + 1*(x19 + (x25 + x26)))))) ≤ 49) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 16 = ((((2*(x1 + (x15 + x16)) + 2*(x4 + (x11 + x12))) + (2*x7 + 2*(x2 + (x5 + x8)))) + ((2*x3 + 1*x26) + (2*(x6 + (x10 + x13)) + 2*(x2 + (x14 + x17))))) + (((2*(x5 + (x14 + x18)) + 1*(x9 + (x14 + x19))) + (2*x21 + 2*(x0 + (x20 + x22)))) + ((2*(x2 + (x20 + x23)) + 2*(x5 + (x20 + x24))) + (1*(x9 + (x20 + x25)) + 1*(x19 + (x25 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf2 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 1) (a2 : x14 = 1) (a3 : x20 = 0)
    (charge : ((((1*(x1 + (x15 + x16)) + 8*x1) + (1*(x4 + (x11 + x12)) + (6*(x7 + (x11 + x13)) + 2*(x11 + (x22 + x25))))) + ((10*(x2 + (x5 + x8)) + (8*(x3 + (x10 + x12)) + 1*(x2 + (x9 + x12)))) + (3*x26 + (3*x7 + 4*(x5 + (x9 + x13)))))) + (((8*x15 + 9*(x0 + (x14 + x16))) + (10*(x2 + (x14 + x17)) + (10*(x5 + (x14 + x18)) + 4*(x9 + (x14 + x19))))) + ((8*(x4 + (x22 + x23)) + (1*((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26))))) + 1*(x3 + (x21 + x23)))) + (9*(x6 + (x21 + x24)) + (1*(x10 + (x21 + x25)) + 6*(x19 + (x25 + x26))))))) ≤ 220) : False := by
  have identity : 10*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 1*x21 + 51 = ((((1*(x1 + (x15 + x16)) + 8*x1) + (1*(x4 + (x11 + x12)) + (6*(x7 + (x11 + x13)) + 2*(x11 + (x22 + x25))))) + ((10*(x2 + (x5 + x8)) + (8*(x3 + (x10 + x12)) + 1*(x2 + (x9 + x12)))) + (3*x26 + (3*x7 + 4*(x5 + (x9 + x13)))))) + (((8*x15 + 9*(x0 + (x14 + x16))) + (10*(x2 + (x14 + x17)) + (10*(x5 + (x14 + x18)) + 4*(x9 + (x14 + x19))))) + ((8*(x4 + (x22 + x23)) + (1*((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26))))) + 1*(x3 + (x21 + x23)))) + (9*(x6 + (x21 + x24)) + (1*(x10 + (x21 + x25)) + 6*(x19 + (x25 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 1) (a2 : x14 = 0) (a3 : x15 = 1)
    (charge : ((((4*x0 + 3*(x5 + (x20 + x24))) + (1*(x4 + (x11 + x12)) + 1*(x7 + (x16 + x18)))) + ((3*(x7 + (x11 + x13)) + 4*(x2 + (x5 + x8))) + (2*x26 + (3*(x2 + (x9 + x12)) + 1*(x5 + (x9 + x13)))))) + (((3*(x1 + (x15 + x16)) + 4*(x3 + (x15 + x17))) + (3*(x6 + (x15 + x18)) + (2*(x10 + (x15 + x19)) + 1*(x1 + (x21 + x22))))) + ((3*(x4 + (x22 + x23)) + 1*(x2 + (x20 + x23))) + (1*(x6 + (x21 + x24)) + (2*(x10 + (x21 + x25)) + 2*(x19 + (x25 + x26))))))) ≤ 82) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 16 = ((((4*x0 + 3*(x5 + (x20 + x24))) + (1*(x4 + (x11 + x12)) + 1*(x7 + (x16 + x18)))) + ((3*(x7 + (x11 + x13)) + 4*(x2 + (x5 + x8))) + (2*x26 + (3*(x2 + (x9 + x12)) + 1*(x5 + (x9 + x13)))))) + (((3*(x1 + (x15 + x16)) + 4*(x3 + (x15 + x17))) + (3*(x6 + (x15 + x18)) + (2*(x10 + (x15 + x19)) + 1*(x1 + (x21 + x22))))) + ((3*(x4 + (x22 + x23)) + 1*(x2 + (x20 + x23))) + (1*(x6 + (x21 + x24)) + (2*(x10 + (x21 + x25)) + 2*(x19 + (x25 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf4 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 1) (a2 : x14 = 0) (a3 : x15 = 0) (a4 : x20 = 1)
    (charge : ((((1*(x1 + (x21 + x22)) + 3*x1) + (3*(x4 + (x11 + x12)) + (3*x17 + 2*x6))) + ((5*(x2 + (x5 + x8)) + 2*(x3 + (x10 + x12))) + (2*x3 + (4*(x19 + (x25 + x26)) + 2*(x6 + (x10 + x13)))))) + (((3*(x5 + (x9 + x13)) + 1*(x4 + (x16 + x17))) + (4*(x7 + (x16 + x18)) + (1*x11 + 3*x21))) + ((4*(x0 + (x20 + x22)) + 5*(x2 + (x20 + x23))) + (5*(x5 + (x20 + x24)) + (1*(x9 + (x20 + x25)) + 1*((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26)))))))))) ≤ 110) : False := by
  have identity : 5*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 26 = ((((1*(x1 + (x21 + x22)) + 3*x1) + (3*(x4 + (x11 + x12)) + (3*x17 + 2*x6))) + ((5*(x2 + (x5 + x8)) + 2*(x3 + (x10 + x12))) + (2*x3 + (4*(x19 + (x25 + x26)) + 2*(x6 + (x10 + x13)))))) + (((3*(x5 + (x9 + x13)) + 1*(x4 + (x16 + x17))) + (4*(x7 + (x16 + x18)) + (1*x11 + 3*x21))) + ((4*(x0 + (x20 + x22)) + 5*(x2 + (x20 + x23))) + (5*(x5 + (x20 + x24)) + (1*(x9 + (x20 + x25)) + 1*((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26)))))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf5 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 1) (a2 : x14 = 0) (a3 : x15 = 0) (a4 : x20 = 0) (a5 : x21 = 1)
    (charge : (((1*x0 + (1*(x4 + (x11 + x12)) + 1*x17)) + (1*(x2 + (x5 + x8)) + (1*(x5 + (x9 + x13)) + 1*(x7 + (x16 + x18))))) + ((1*x19 + (1*(x1 + (x21 + x22)) + 1*(x3 + (x21 + x23)))) + (1*(x6 + (x21 + x24)) + (1*(x10 + (x21 + x25)) + 1*x26)))) ≤ 20) : False := by
  have identity : 1*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 4 = (((1*x0 + (1*(x4 + (x11 + x12)) + 1*x17)) + (1*(x2 + (x5 + x8)) + (1*(x5 + (x9 + x13)) + 1*(x7 + (x16 + x18))))) + ((1*x19 + (1*(x1 + (x21 + x22)) + 1*(x3 + (x21 + x23)))) + (1*(x6 + (x21 + x24)) + (1*(x10 + (x21 + x25)) + 1*x26)))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf6 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 1) (a2 : x14 = 0) (a3 : x15 = 0) (a4 : x20 = 0) (a5 : x21 = 0)
    (charge : ((((6*x0 + 6*x1) + (2*(x4 + (x11 + x12)) + 2*(x11 + (x22 + x25)))) + ((4*x25 + 7*(x2 + (x5 + x8))) + (6*x3 + (3*(x18 + (x24 + x26)) + 5*(x2 + (x9 + x12)))))) + (((1*(x5 + (x9 + x13)) + 2*(x11 + (x16 + x19))) + (2*(x4 + (x16 + x17)) + (3*(x7 + (x16 + x18)) + 4*x19))) + ((6*(x6 + (x10 + x13)) + 2*(x4 + (x22 + x23))) + (3*(x7 + (x22 + x24)) + (1*((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25))))) + 4*(x17 + (x23 + x26))))))) ≤ 126) : False := by
  have identity : 7*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 8 = ((((6*x0 + 6*x1) + (2*(x4 + (x11 + x12)) + 2*(x11 + (x22 + x25)))) + ((4*x25 + 7*(x2 + (x5 + x8))) + (6*x3 + (3*(x18 + (x24 + x26)) + 5*(x2 + (x9 + x12)))))) + (((1*(x5 + (x9 + x13)) + 2*(x11 + (x16 + x19))) + (2*(x4 + (x16 + x17)) + (3*(x7 + (x16 + x18)) + 4*x19))) + ((6*(x6 + (x10 + x13)) + 2*(x4 + (x22 + x23))) + (3*(x7 + (x22 + x24)) + (1*((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25))))) + 4*(x17 + (x23 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf7 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 0) (a2 : x6 = 1) (a3 : x14 = 1)
    (charge : ((((5*x1 + 2*(x7 + (x11 + x13))) + (2*(x10 + (x21 + x25)) + 6*(x3 + (x6 + x8)))) + ((3*x4 + 3*(x4 + (x11 + x12))) + (1*(x11 + (x22 + x25)) + (3*(x2 + (x9 + x12)) + 4*(x6 + (x10 + x13)))))) + (((2*(x1 + (x21 + x22)) + 6*(x0 + (x14 + x16))) + (6*(x2 + (x14 + x17)) + (6*(x6 + (x15 + x18)) + 3*(x9 + (x14 + x19))))) + ((4*(x7 + (x22 + x24)) + 3*x26) + (6*(x2 + (x20 + x23)) + (2*(x6 + (x21 + x24)) + 3*(x19 + (x25 + x26))))))) ≤ 129) : False := by
  have identity : 6*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + (1*x1 + 1*x22) + 30 = ((((5*x1 + 2*(x7 + (x11 + x13))) + (2*(x10 + (x21 + x25)) + 6*(x3 + (x6 + x8)))) + ((3*x4 + 3*(x4 + (x11 + x12))) + (1*(x11 + (x22 + x25)) + (3*(x2 + (x9 + x12)) + 4*(x6 + (x10 + x13)))))) + (((2*(x1 + (x21 + x22)) + 6*(x0 + (x14 + x16))) + (6*(x2 + (x14 + x17)) + (6*(x6 + (x15 + x18)) + 3*(x9 + (x14 + x19))))) + ((4*(x7 + (x22 + x24)) + 3*x26) + (6*(x2 + (x20 + x23)) + (2*(x6 + (x21 + x24)) + 3*(x19 + (x25 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf8 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 0) (a2 : x6 = 1) (a3 : x14 = 0)
    (charge : (((2*x0 + (1*x1 + 1*(x7 + (x22 + x24)))) + ((2*(x3 + (x6 + x8)) + 1*x11) + (1*(x7 + (x11 + x13)) + 2*(x2 + (x9 + x12))))) + ((2*(x6 + (x10 + x13)) + (2*(x4 + (x16 + x17)) + 2*(x6 + (x15 + x18)))) + ((1*(x1 + (x21 + x22)) + 2*(x2 + (x20 + x23))) + (1*(x6 + (x21 + x24)) + 2*(x19 + (x25 + x26)))))) ≤ 40) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 1*x13 + 7 = (((2*x0 + (1*x1 + 1*(x7 + (x22 + x24)))) + ((2*(x3 + (x6 + x8)) + 1*x11) + (1*(x7 + (x11 + x13)) + 2*(x2 + (x9 + x12))))) + ((2*(x6 + (x10 + x13)) + (2*(x4 + (x16 + x17)) + 2*(x6 + (x15 + x18)))) + ((1*(x1 + (x21 + x22)) + 2*(x2 + (x20 + x23))) + (1*(x6 + (x21 + x24)) + 2*(x19 + (x25 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf9 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 0) (a2 : x6 = 0) (a3 : x14 = 1)
    (charge : ((((1*(x3 + (x21 + x23)) + 1*(x4 + (x11 + x12))) + (1*x8 + 1*(x10 + (x15 + x19)))) + ((2*(x4 + (x7 + x8)) + 2*(x3 + (x10 + x12))) + (1*(x11 + (x22 + x25)) + (2*x13 + 1*(x7 + (x11 + x13)))))) + (((2*x15 + 3*(x0 + (x14 + x16))) + (3*(x2 + (x14 + x17)) + (2*(x9 + (x14 + x19)) + 2*(x1 + (x21 + x22))))) + ((1*x25 + 1*x1) + (2*(x2 + (x20 + x23)) + (1*(x9 + (x20 + x25)) + 3*(x18 + (x24 + x26))))))) ≤ 57) : False := by
  have identity : 3*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 7 = ((((1*(x3 + (x21 + x23)) + 1*(x4 + (x11 + x12))) + (1*x8 + 1*(x10 + (x15 + x19)))) + ((2*(x4 + (x7 + x8)) + 2*(x3 + (x10 + x12))) + (1*(x11 + (x22 + x25)) + (2*x13 + 1*(x7 + (x11 + x13)))))) + (((2*x15 + 3*(x0 + (x14 + x16))) + (3*(x2 + (x14 + x17)) + (2*(x9 + (x14 + x19)) + 2*(x1 + (x21 + x22))))) + ((1*x25 + 1*x1) + (2*(x2 + (x20 + x23)) + (1*(x9 + (x20 + x25)) + 3*(x18 + (x24 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 1) (a1 : x5 = 0) (a2 : x6 = 0) (a3 : x14 = 0)
    (charge : ((((4*x0 + 6*x1) + (1*(x7 + (x16 + x18)) + (2*x8 + 6*(x10 + (x21 + x25))))) + ((5*(x4 + (x7 + x8)) + 1*(x1 + (x21 + x22))) + (6*(x11 + (x16 + x19)) + (7*x13 + 7*(x2 + (x9 + x12)))))) + (((1*x3 + 6*(x3 + (x15 + x17))) + (1*(x7 + (x22 + x24)) + (1*(x10 + (x15 + x19)) + 1*(x11 + (x22 + x25))))) + ((2*(x4 + (x22 + x23)) + 3*(x0 + (x20 + x22))) + (4*(x2 + (x20 + x23)) + (1*(x17 + (x23 + x26)) + 6*(x18 + (x24 + x26))))))) ≤ 122) : False := by
  have identity : 7*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 1*x22 + 4 = ((((4*x0 + 6*x1) + (1*(x7 + (x16 + x18)) + (2*x8 + 6*(x10 + (x21 + x25))))) + ((5*(x4 + (x7 + x8)) + 1*(x1 + (x21 + x22))) + (6*(x11 + (x16 + x19)) + (7*x13 + 7*(x2 + (x9 + x12)))))) + (((1*x3 + 6*(x3 + (x15 + x17))) + (1*(x7 + (x22 + x24)) + (1*(x10 + (x15 + x19)) + 1*(x11 + (x22 + x25))))) + ((2*(x4 + (x22 + x23)) + 3*(x0 + (x20 + x22))) + (4*(x2 + (x20 + x23)) + (1*(x17 + (x23 + x26)) + 6*(x18 + (x24 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x5 = 1) (a3 : x14 = 1)
    (charge : ((((1*(x10 + (x21 + x25)) + 2*x1) + (2*(x7 + (x11 + x13)) + 2*x26)) + ((3*(x3 + (x6 + x8)) + 1*(x4 + (x11 + x12))) + (2*(x3 + (x10 + x12)) + (1*(x5 + (x9 + x13)) + 1*(x1 + (x21 + x22)))))) + (((3*(x0 + (x14 + x16)) + 3*(x3 + (x15 + x17))) + (3*(x5 + (x14 + x18)) + 2*(x9 + (x14 + x19)))) + ((2*(x4 + (x22 + x23)) + 1*x7) + (1*(x3 + (x21 + x23)) + (3*(x5 + (x20 + x24)) + 2*(x19 + (x25 + x26))))))) ≤ 65) : False := by
  have identity : 3*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + (1*x19 + 1*x26) + 15 = ((((1*(x10 + (x21 + x25)) + 2*x1) + (2*(x7 + (x11 + x13)) + 2*x26)) + ((3*(x3 + (x6 + x8)) + 1*(x4 + (x11 + x12))) + (2*(x3 + (x10 + x12)) + (1*(x5 + (x9 + x13)) + 1*(x1 + (x21 + x22)))))) + (((3*(x0 + (x14 + x16)) + 3*(x3 + (x15 + x17))) + (3*(x5 + (x14 + x18)) + 2*(x9 + (x14 + x19)))) + ((2*(x4 + (x22 + x23)) + 1*x7) + (1*(x3 + (x21 + x23)) + (3*(x5 + (x20 + x24)) + 2*(x19 + (x25 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x5 = 1) (a3 : x14 = 0)
    (charge : (((2*x0 + (1*x1 + 2*(x7 + (x16 + x18)))) + ((2*(x3 + (x6 + x8)) + 1*(x4 + (x11 + x12))) + (2*(x3 + (x10 + x12)) + 2*(x5 + (x9 + x13))))) + ((1*x11 + (2*(x3 + (x15 + x17)) + 1*(x1 + (x21 + x22)))) + ((1*(x4 + (x22 + x23)) + 1*(x3 + (x21 + x23))) + (2*(x5 + (x20 + x24)) + 2*(x19 + (x25 + x26)))))) ≤ 40) : False := by
  have identity : 2*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 1*x12 + 7 = (((2*x0 + (1*x1 + 2*(x7 + (x16 + x18)))) + ((2*(x3 + (x6 + x8)) + 1*(x4 + (x11 + x12))) + (2*(x3 + (x10 + x12)) + 2*(x5 + (x9 + x13))))) + ((1*x11 + (2*(x3 + (x15 + x17)) + 1*(x1 + (x21 + x22)))) + ((1*(x4 + (x22 + x23)) + 1*(x3 + (x21 + x23))) + (2*(x5 + (x20 + x24)) + 2*(x19 + (x25 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 1) (a2 : x5 = 0)
    (charge : (((2*x1 + (3*(x7 + (x11 + x13)) + 1*(x4 + (x7 + x8)))) + ((2*(x4 + (x16 + x17)) + 3*(x3 + (x6 + x8))) + (4*x25 + 1*(x4 + (x11 + x12))))) + (((3*(x3 + (x10 + x12)) + 1*(x6 + (x10 + x13))) + (2*(x1 + (x15 + x16)) + 2*(x3 + (x15 + x17)))) + ((4*(x9 + (x14 + x19)) + 4*(x0 + (x20 + x22))) + (4*(x3 + (x21 + x23)) + 4*(x18 + (x24 + x26)))))) ≤ 74) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 8 = (((2*x1 + (3*(x7 + (x11 + x13)) + 1*(x4 + (x7 + x8)))) + ((2*(x4 + (x16 + x17)) + 3*(x3 + (x6 + x8))) + (4*x25 + 1*(x4 + (x11 + x12))))) + (((3*(x3 + (x10 + x12)) + 1*(x6 + (x10 + x13))) + (2*(x1 + (x15 + x16)) + 2*(x3 + (x15 + x17)))) + ((4*(x9 + (x14 + x19)) + 4*(x0 + (x20 + x22))) + (4*(x3 + (x21 + x23)) + 4*(x18 + (x24 + x26)))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 1)
    (charge : ((((2*x0 + 2*(x4 + (x16 + x17))) + (1*(x6 + (x10 + x13)) + (1*(x19 + (x25 + x26)) + 3*(x10 + (x15 + x19))))) + ((4*(x4 + (x7 + x8)) + 2*(x1 + (x21 + x22))) + (2*x13 + (4*(x4 + (x11 + x12)) + 1*(x5 + (x9 + x13)))))) + (((2*(x4 + (x22 + x23)) + 1*(x6 + (x15 + x18))) + (2*(x0 + (x14 + x16)) + (2*(x5 + (x14 + x18)) + 2*x1))) + ((2*(x6 + (x21 + x24)) + 1*(x18 + (x24 + x26))) + (1*(x5 + (x20 + x24)) + (3*(x9 + (x20 + x25)) + 2*(x17 + (x23 + x26))))))) ≤ 74) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 8 = ((((2*x0 + 2*(x4 + (x16 + x17))) + (1*(x6 + (x10 + x13)) + (1*(x19 + (x25 + x26)) + 3*(x10 + (x15 + x19))))) + ((4*(x4 + (x7 + x8)) + 2*(x1 + (x21 + x22))) + (2*x13 + (4*(x4 + (x11 + x12)) + 1*(x5 + (x9 + x13)))))) + (((2*(x4 + (x22 + x23)) + 1*(x6 + (x15 + x18))) + (2*(x0 + (x14 + x16)) + (2*(x5 + (x14 + x18)) + 2*x1))) + ((2*(x6 + (x21 + x24)) + 1*(x18 + (x24 + x26))) + (1*(x5 + (x20 + x24)) + (3*(x9 + (x20 + x25)) + 2*(x17 + (x23 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 0) (a3 : x14 = 1)
    (charge : ((((2*(x6 + (x21 + x24)) + 2*x1) + (1*(x6 + (x10 + x13)) + 3*(x7 + (x11 + x13)))) + ((4*x8 + 3*(x10 + (x15 + x19))) + (4*x12 + 1*(x6 + (x15 + x18))))) + (((2*(x1 + (x21 + x22)) + 4*(x0 + (x14 + x16))) + (3*(x5 + (x14 + x18)) + 1*(x9 + (x14 + x19)))) + ((1*(x7 + (x22 + x24)) + 1*(x11 + (x22 + x25))) + (1*(x5 + (x20 + x24)) + (3*(x9 + (x20 + x25)) + 4*(x17 + (x23 + x26))))))) ≤ 70) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 4 = ((((2*(x6 + (x21 + x24)) + 2*x1) + (1*(x6 + (x10 + x13)) + 3*(x7 + (x11 + x13)))) + ((4*x8 + 3*(x10 + (x15 + x19))) + (4*x12 + 1*(x6 + (x15 + x18))))) + (((2*(x1 + (x21 + x22)) + 4*(x0 + (x14 + x16))) + (3*(x5 + (x14 + x18)) + 1*(x9 + (x14 + x19)))) + ((1*(x7 + (x22 + x24)) + 1*(x11 + (x22 + x25))) + (1*(x5 + (x20 + x24)) + (3*(x9 + (x20 + x25)) + 4*(x17 + (x23 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

private theorem layer3leaf16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
    (a0 : x2 = 0) (a1 : x3 = 0) (a2 : x4 = 0) (a3 : x14 = 0)
    (charge : ((((4*x0 + 1*(x6 + (x10 + x13))) + (2*(x10 + (x21 + x25)) + 3*(x11 + (x16 + x19)))) + ((4*x8 + 1*(x7 + (x11 + x13))) + (4*x12 + 2*(x5 + (x9 + x13))))) + (((1*(x7 + (x16 + x18)) + 3*(x6 + (x15 + x18))) + (1*(x10 + (x15 + x19)) + 2*(x1 + (x21 + x22)))) + ((2*(x7 + (x22 + x24)) + 2*x1) + (2*(x5 + (x20 + x24)) + (2*(x9 + (x20 + x25)) + 4*(x17 + (x23 + x26))))))) ≤ 66) : False := by
  have identity : 4*((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) + 0 + 0 = ((((4*x0 + 1*(x6 + (x10 + x13))) + (2*(x10 + (x21 + x25)) + 3*(x11 + (x16 + x19)))) + ((4*x8 + 1*(x7 + (x11 + x13))) + (4*x12 + 2*(x5 + (x9 + x13))))) + (((1*(x7 + (x16 + x18)) + 3*(x6 + (x15 + x18))) + (1*(x10 + (x15 + x19)) + 2*(x1 + (x21 + x22)))) + ((2*(x7 + (x22 + x24)) + 2*x1) + (2*(x5 + (x20 + x24)) + (2*(x9 + (x20 + x25)) + 4*(x17 + (x23 + x26))))))) + 0 := by omega
  rw [size] at identity
  omega

-- New-link pair masks in variable order: 5 6 9 10 12 17 18 20 24 33 34 36 40 48 65 66 68 72 80 96 129 130 132 136 144 160 192
theorem parent3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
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
    (t0 : (x2 + (x5 + x8)) ≤ 2)
    (t1 : (x3 + (x6 + x8)) ≤ 2)
    (t2 : (x4 + (x7 + x8)) ≤ 2)
    (t3 : (x2 + (x9 + x12)) ≤ 2)
    (t4 : (x3 + (x10 + x12)) ≤ 2)
    (t5 : (x4 + (x11 + x12)) ≤ 2)
    (t6 : (x5 + (x9 + x13)) ≤ 2)
    (t7 : (x6 + (x10 + x13)) ≤ 2)
    (t8 : (x7 + (x11 + x13)) ≤ 2)
    (t9 : (x0 + (x14 + x16)) ≤ 2)
    (t10 : (x1 + (x15 + x16)) ≤ 2)
    (t11 : (x2 + (x14 + x17)) ≤ 2)
    (t12 : (x3 + (x15 + x17)) ≤ 2)
    (t13 : (x4 + (x16 + x17)) ≤ 2)
    (t14 : (x5 + (x14 + x18)) ≤ 2)
    (t15 : (x6 + (x15 + x18)) ≤ 2)
    (t16 : (x7 + (x16 + x18)) ≤ 2)
    (t17 : (x9 + (x14 + x19)) ≤ 2)
    (t18 : (x10 + (x15 + x19)) ≤ 2)
    (t19 : (x11 + (x16 + x19)) ≤ 2)
    (t20 : (x0 + (x20 + x22)) ≤ 2)
    (t21 : (x1 + (x21 + x22)) ≤ 2)
    (t22 : (x2 + (x20 + x23)) ≤ 2)
    (t23 : (x3 + (x21 + x23)) ≤ 2)
    (t24 : (x4 + (x22 + x23)) ≤ 2)
    (t25 : (x5 + (x20 + x24)) ≤ 2)
    (t26 : (x6 + (x21 + x24)) ≤ 2)
    (t27 : (x7 + (x22 + x24)) ≤ 2)
    (t28 : (x9 + (x20 + x25)) ≤ 2)
    (t29 : (x10 + (x21 + x25)) ≤ 2)
    (t30 : (x11 + (x22 + x25)) ≤ 2)
    (t31 : (x17 + (x23 + x26)) ≤ 2)
    (t32 : (x18 + (x24 + x26)) ≤ 2)
    (t33 : (x19 + (x25 + x26)) ≤ 2)
    (t34 : ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26))))) ≤ 16)
    (t35 : ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26))))) ≤ 16)
    (t36 : ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25))))) ≤ 16)
    : False := by
  by_cases z0 : x2 = 1
  ·
    by_cases z1 : x5 = 1
    ·
      by_cases z2 : x14 = 1
      ·
        by_cases z3 : x20 = 1
        ·
          exact layer3leaf1 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t10) (Nat.mul_le_mul_left 2 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b7) (Nat.mul_le_mul_left 2 t0))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b3) (Nat.mul_le_mul_left 1 b26)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.mul_le_mul_left 2 t11)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t14) (Nat.mul_le_mul_left 1 t17)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b21) (Nat.mul_le_mul_left 2 t20))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.mul_le_mul_left 2 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 1 t33)))))
        ·
          have z3n : x20 = 0 := boundedZero b20 z3
          exact layer3leaf2 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t10) (Nat.mul_le_mul_left 8 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t5) (Nat.add_le_add (Nat.mul_le_mul_left 6 t8) (Nat.mul_le_mul_left 2 t30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 t0) (Nat.add_le_add (Nat.mul_le_mul_left 8 t4) (Nat.mul_le_mul_left 1 t3))) (Nat.add_le_add (Nat.mul_le_mul_left 3 b26) (Nat.add_le_add (Nat.mul_le_mul_left 3 b7) (Nat.mul_le_mul_left 4 t6))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 b15) (Nat.mul_le_mul_left 9 t9)) (Nat.add_le_add (Nat.mul_le_mul_left 10 t11) (Nat.add_le_add (Nat.mul_le_mul_left 10 t14) (Nat.mul_le_mul_left 4 t17)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 t24) (Nat.add_le_add (Nat.mul_le_mul_left 1 t34) (Nat.mul_le_mul_left 1 t23))) (Nat.add_le_add (Nat.mul_le_mul_left 9 t26) (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.mul_le_mul_left 6 t33))))))
      ·
        have z2n : x14 = 0 := boundedZero b14 z2
        by_cases z3 : x15 = 1
        ·
          exact layer3leaf3 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b0) (Nat.mul_le_mul_left 3 t25)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t5) (Nat.mul_le_mul_left 1 t16))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t8) (Nat.mul_le_mul_left 4 t0)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b26) (Nat.add_le_add (Nat.mul_le_mul_left 3 t3) (Nat.mul_le_mul_left 1 t6))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t10) (Nat.mul_le_mul_left 4 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t15) (Nat.add_le_add (Nat.mul_le_mul_left 2 t18) (Nat.mul_le_mul_left 1 t21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t24) (Nat.mul_le_mul_left 1 t22)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t26) (Nat.add_le_add (Nat.mul_le_mul_left 2 t29) (Nat.mul_le_mul_left 2 t33))))))
        ·
          have z3n : x15 = 0 := boundedZero b15 z3
          by_cases z4 : x20 = 1
          ·
            exact layer3leaf4 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3n z4 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t21) (Nat.mul_le_mul_left 3 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t5) (Nat.add_le_add (Nat.mul_le_mul_left 3 b17) (Nat.mul_le_mul_left 2 b6)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 t0) (Nat.mul_le_mul_left 2 t4)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b3) (Nat.add_le_add (Nat.mul_le_mul_left 4 t33) (Nat.mul_le_mul_left 2 t7))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t6) (Nat.mul_le_mul_left 1 t13)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t16) (Nat.add_le_add (Nat.mul_le_mul_left 1 b11) (Nat.mul_le_mul_left 3 b21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t20) (Nat.mul_le_mul_left 5 t22)) (Nat.add_le_add (Nat.mul_le_mul_left 5 t25) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 1 t35))))))
          ·
            have z4n : x20 = 0 := boundedZero b20 z4
            by_cases z5 : x21 = 1
            ·
              exact layer3leaf5 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3n z4n z5 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b0) (Nat.add_le_add (Nat.mul_le_mul_left 1 t5) (Nat.mul_le_mul_left 1 b17))) (Nat.add_le_add (Nat.mul_le_mul_left 1 t0) (Nat.add_le_add (Nat.mul_le_mul_left 1 t6) (Nat.mul_le_mul_left 1 t16)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b19) (Nat.add_le_add (Nat.mul_le_mul_left 1 t21) (Nat.mul_le_mul_left 1 t23))) (Nat.add_le_add (Nat.mul_le_mul_left 1 t26) (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.mul_le_mul_left 1 b26)))))
            ·
              have z5n : x21 = 0 := boundedZero b21 z5
              exact layer3leaf6 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1 z2n z3n z4n z5n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 b0) (Nat.mul_le_mul_left 6 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t5) (Nat.mul_le_mul_left 2 t30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b25) (Nat.mul_le_mul_left 7 t0)) (Nat.add_le_add (Nat.mul_le_mul_left 6 b3) (Nat.add_le_add (Nat.mul_le_mul_left 3 t32) (Nat.mul_le_mul_left 5 t3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t6) (Nat.mul_le_mul_left 2 t19)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t13) (Nat.add_le_add (Nat.mul_le_mul_left 3 t16) (Nat.mul_le_mul_left 4 b19)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 t7) (Nat.mul_le_mul_left 2 t24)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t27) (Nat.add_le_add (Nat.mul_le_mul_left 1 t36) (Nat.mul_le_mul_left 4 t31))))))
    ·
      have z1n : x5 = 0 := boundedZero b5 z1
      by_cases z2 : x6 = 1
      ·
        by_cases z3 : x14 = 1
        ·
          exact layer3leaf7 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 b1) (Nat.mul_le_mul_left 2 t8)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t29) (Nat.mul_le_mul_left 6 t1))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 b4) (Nat.mul_le_mul_left 3 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t30) (Nat.add_le_add (Nat.mul_le_mul_left 3 t3) (Nat.mul_le_mul_left 4 t7))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t21) (Nat.mul_le_mul_left 6 t9)) (Nat.add_le_add (Nat.mul_le_mul_left 6 t11) (Nat.add_le_add (Nat.mul_le_mul_left 6 t15) (Nat.mul_le_mul_left 3 t17)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t27) (Nat.mul_le_mul_left 3 b26)) (Nat.add_le_add (Nat.mul_le_mul_left 6 t22) (Nat.add_le_add (Nat.mul_le_mul_left 2 t26) (Nat.mul_le_mul_left 3 t33))))))
        ·
          have z3n : x14 = 0 := boundedZero b14 z3
          exact layer3leaf8 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b0) (Nat.add_le_add (Nat.mul_le_mul_left 1 b1) (Nat.mul_le_mul_left 1 t27))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t1) (Nat.mul_le_mul_left 1 b11)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t8) (Nat.mul_le_mul_left 2 t3)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t7) (Nat.add_le_add (Nat.mul_le_mul_left 2 t13) (Nat.mul_le_mul_left 2 t15))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t21) (Nat.mul_le_mul_left 2 t22)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t26) (Nat.mul_le_mul_left 2 t33)))))
      ·
        have z2n : x6 = 0 := boundedZero b6 z2
        by_cases z3 : x14 = 1
        ·
          exact layer3leaf9 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t23) (Nat.mul_le_mul_left 1 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 1 b8) (Nat.mul_le_mul_left 1 t18))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t2) (Nat.mul_le_mul_left 2 t4)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t30) (Nat.add_le_add (Nat.mul_le_mul_left 2 b13) (Nat.mul_le_mul_left 1 t8))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b15) (Nat.mul_le_mul_left 3 t9)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t11) (Nat.add_le_add (Nat.mul_le_mul_left 2 t17) (Nat.mul_le_mul_left 2 t21)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b25) (Nat.mul_le_mul_left 1 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t22) (Nat.add_le_add (Nat.mul_le_mul_left 1 t28) (Nat.mul_le_mul_left 3 t32))))))
        ·
          have z3n : x14 = 0 := boundedZero b14 z3
          exact layer3leaf10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0 z1n z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b0) (Nat.mul_le_mul_left 6 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t16) (Nat.add_le_add (Nat.mul_le_mul_left 2 b8) (Nat.mul_le_mul_left 6 t29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 t2) (Nat.mul_le_mul_left 1 t21)) (Nat.add_le_add (Nat.mul_le_mul_left 6 t19) (Nat.add_le_add (Nat.mul_le_mul_left 7 b13) (Nat.mul_le_mul_left 7 t3))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b3) (Nat.mul_le_mul_left 6 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.add_le_add (Nat.mul_le_mul_left 1 t18) (Nat.mul_le_mul_left 1 t30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t24) (Nat.mul_le_mul_left 3 t20)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t22) (Nat.add_le_add (Nat.mul_le_mul_left 1 t31) (Nat.mul_le_mul_left 6 t32))))))
  ·
    have z0n : x2 = 0 := boundedZero b2 z0
    by_cases z1 : x3 = 1
    ·
      by_cases z2 : x5 = 1
      ·
        by_cases z3 : x14 = 1
        ·
          exact layer3leaf11 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2 z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t29) (Nat.mul_le_mul_left 2 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t8) (Nat.mul_le_mul_left 2 b26))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t1) (Nat.mul_le_mul_left 1 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.add_le_add (Nat.mul_le_mul_left 1 t6) (Nat.mul_le_mul_left 1 t21))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t9) (Nat.mul_le_mul_left 3 t12)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t14) (Nat.mul_le_mul_left 2 t17))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t24) (Nat.mul_le_mul_left 1 b7)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t23) (Nat.add_le_add (Nat.mul_le_mul_left 3 t25) (Nat.mul_le_mul_left 2 t33))))))
        ·
          have z3n : x14 = 0 := boundedZero b14 z3
          exact layer3leaf12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2 z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b0) (Nat.add_le_add (Nat.mul_le_mul_left 1 b1) (Nat.mul_le_mul_left 2 t16))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t1) (Nat.mul_le_mul_left 1 t5)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t4) (Nat.mul_le_mul_left 2 t6)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 b11) (Nat.add_le_add (Nat.mul_le_mul_left 2 t12) (Nat.mul_le_mul_left 1 t21))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t24) (Nat.mul_le_mul_left 1 t23)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.mul_le_mul_left 2 t33)))))
      ·
        have z2n : x5 = 0 := boundedZero b5 z2
        exact layer3leaf13 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1 z2n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b1) (Nat.add_le_add (Nat.mul_le_mul_left 3 t8) (Nat.mul_le_mul_left 1 t2))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t13) (Nat.mul_le_mul_left 3 t1)) (Nat.add_le_add (Nat.mul_le_mul_left 4 b25) (Nat.mul_le_mul_left 1 t5)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 t4) (Nat.mul_le_mul_left 1 t7)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t10) (Nat.mul_le_mul_left 2 t12))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t17) (Nat.mul_le_mul_left 4 t20)) (Nat.add_le_add (Nat.mul_le_mul_left 4 t23) (Nat.mul_le_mul_left 4 t32)))))
    ·
      have z1n : x3 = 0 := boundedZero b3 z1
      by_cases z2 : x4 = 1
      ·
        exact layer3leaf14 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 b0) (Nat.mul_le_mul_left 2 t13)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t7) (Nat.add_le_add (Nat.mul_le_mul_left 1 t33) (Nat.mul_le_mul_left 3 t18)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 t2) (Nat.mul_le_mul_left 2 t21)) (Nat.add_le_add (Nat.mul_le_mul_left 2 b13) (Nat.add_le_add (Nat.mul_le_mul_left 4 t5) (Nat.mul_le_mul_left 1 t6))))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t24) (Nat.mul_le_mul_left 1 t15)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t9) (Nat.add_le_add (Nat.mul_le_mul_left 2 t14) (Nat.mul_le_mul_left 2 b1)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t26) (Nat.mul_le_mul_left 1 t32)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t25) (Nat.add_le_add (Nat.mul_le_mul_left 3 t28) (Nat.mul_le_mul_left 2 t31))))))
      ·
        have z2n : x4 = 0 := boundedZero b4 z2
        by_cases z3 : x14 = 1
        ·
          exact layer3leaf15 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2n z3 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t26) (Nat.mul_le_mul_left 2 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t7) (Nat.mul_le_mul_left 3 t8))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b8) (Nat.mul_le_mul_left 3 t18)) (Nat.add_le_add (Nat.mul_le_mul_left 4 b12) (Nat.mul_le_mul_left 1 t15)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t21) (Nat.mul_le_mul_left 4 t9)) (Nat.add_le_add (Nat.mul_le_mul_left 3 t14) (Nat.mul_le_mul_left 1 t17))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t27) (Nat.mul_le_mul_left 1 t30)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t25) (Nat.add_le_add (Nat.mul_le_mul_left 3 t28) (Nat.mul_le_mul_left 4 t31))))))
        ·
          have z3n : x14 = 0 := boundedZero b14 z3
          exact layer3leaf16 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size z0n z1n z2n z3n (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b0) (Nat.mul_le_mul_left 1 t7)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t29) (Nat.mul_le_mul_left 3 t19))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 b8) (Nat.mul_le_mul_left 1 t8)) (Nat.add_le_add (Nat.mul_le_mul_left 4 b12) (Nat.mul_le_mul_left 2 t6)))) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1 t16) (Nat.mul_le_mul_left 3 t15)) (Nat.add_le_add (Nat.mul_le_mul_left 1 t18) (Nat.mul_le_mul_left 2 t21))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 t27) (Nat.mul_le_mul_left 2 b1)) (Nat.add_le_add (Nat.mul_le_mul_left 2 t25) (Nat.add_le_add (Nat.mul_le_mul_left 2 t28) (Nat.mul_le_mul_left 4 t31))))))

#print axioms parent3

theorem classified3 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 : Nat)
    (size : ((((x0 + (x1 + x2)) + (x3 + (x4 + x5))) + ((x6 + (x7 + x8)) + ((x9 + x10) + (x11 + x12)))) + (((x13 + (x14 + x15)) + ((x16 + x17) + (x18 + x19))) + ((x20 + (x21 + x22)) + ((x23 + x24) + (x25 + x26))))) = 17)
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
    (t0 : (x2 + (x5 + x8)) ≤ 2)
    (t1 : (x3 + (x6 + x8)) ≤ 2)
    (t2 : (x4 + (x7 + x8)) ≤ 2)
    (t3 : (x2 + (x9 + x12)) ≤ 2)
    (t4 : (x3 + (x10 + x12)) ≤ 2)
    (t5 : (x4 + (x11 + x12)) ≤ 2)
    (t6 : (x5 + (x9 + x13)) ≤ 2)
    (t7 : (x6 + (x10 + x13)) ≤ 2)
    (t8 : (x7 + (x11 + x13)) ≤ 2)
    (t9 : (x0 + (x14 + x16)) ≤ 2)
    (t10 : (x1 + (x15 + x16)) ≤ 2)
    (t11 : (x2 + (x14 + x17)) ≤ 2)
    (t12 : (x3 + (x15 + x17)) ≤ 2)
    (t13 : (x4 + (x16 + x17)) ≤ 2)
    (t14 : (x5 + (x14 + x18)) ≤ 2)
    (t15 : (x6 + (x15 + x18)) ≤ 2)
    (t16 : (x7 + (x16 + x18)) ≤ 2)
    (t17 : (x9 + (x14 + x19)) ≤ 2)
    (t18 : (x10 + (x15 + x19)) ≤ 2)
    (t19 : (x11 + (x16 + x19)) ≤ 2)
    (t20 : (x0 + (x20 + x22)) ≤ 2)
    (t21 : (x1 + (x21 + x22)) ≤ 2)
    (t22 : (x2 + (x20 + x23)) ≤ 2)
    (t23 : (x3 + (x21 + x23)) ≤ 2)
    (t24 : (x4 + (x22 + x23)) ≤ 2)
    (t25 : (x5 + (x20 + x24)) ≤ 2)
    (t26 : (x6 + (x21 + x24)) ≤ 2)
    (t27 : (x7 + (x22 + x24)) ≤ 2)
    (t28 : (x9 + (x20 + x25)) ≤ 2)
    (t29 : (x10 + (x21 + x25)) ≤ 2)
    (t30 : (x11 + (x22 + x25)) ≤ 2)
    (t31 : (x17 + (x23 + x26)) ≤ 2)
    (t32 : (x18 + (x24 + x26)) ≤ 2)
    (t33 : (x19 + (x25 + x26)) ≤ 2)
    : 17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26))))) ∨ 17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26))))) ∨ 17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25))))) := by
  by_contra noMember
  have neg0 : ¬ (17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26)))))) := fun h => noMember (Or.inl h)
  have omit0 : ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x14)) + ((x15 + x23) + (x24 + (x25 + x26))))) ≤ 16 := by omega
  have neg1 : ¬ (17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26)))))) := fun h => noMember (Or.inr (Or.inl h))
  have omit1 : ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x20 + (x21 + x26))))) ≤ 16 := by omega
  have neg2 : ¬ (17 ≤ ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25)))))) := fun h => noMember (Or.inr (Or.inr h))
  have omit2 : ((((x0 + x1) + (x2 + x3)) + ((x4 + x5) + (x6 + x7))) + (((x9 + x10) + (x11 + x17)) + ((x18 + x19) + (x23 + (x24 + x25))))) ≤ 16 := by omega
  exact parent3 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 size b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30 t31 t32 t33 omit0 omit1 omit2

#print axioms classified3

end FleetHelpers.UncoveredPairNine

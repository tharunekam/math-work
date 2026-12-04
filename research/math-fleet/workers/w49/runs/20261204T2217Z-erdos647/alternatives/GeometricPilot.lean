module

public import WheelCoverGeometric

/-!
# Geometric mask comparison on a largest upper block

The row list is the 40-rule subset for block 90 of the doubling interval.
The source selection table is upper-block-rules.json, SHA-256
`3d72e7cebe520a58c2b312e7d93a573b4a63fd157d359785c3288d2187dc2eb2`.
Both arithmetic declarations omit primality checks and use the same literal
rows. They measure the geometric computation independently of the raw pilot.
-/

@[expose] public section

namespace W49.GeometricPilot

def rows : List (ℕ × ℕ) := [
  (17, 14), (19, 16), (23, 17), (29, 5), (31, 2), (37, 24),
  (41, 15), (43, 28), (47, 30), (53, 49), (59, 54), (61, 37),
  (67, 2), (71, 69), (73, 16), (79, 27), (83, 67), (89, 88),
  (97, 39), (103, 64), (107, 20), (109, 91), (113, 38), (127, 25),
  (131, 106), (137, 74), (151, 100), (157, 7), (167, 122), (173, 1),
  (197, 109), (211, 113), (223, 195), (239, 216), (251, 142), (257, 95),
  (349, 20), (631, 246), (911, 467), (2897, 2270)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_256 :
    W49.WheelCoverGeometric.geometricUnionMask 33648268 256 rows % 2^256
      = 2^256-1 := by decide +kernel

#print axioms W49.GeometricPilot.mask_256

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_65536 :
    W49.WheelCoverGeometric.geometricUnionMask 33648268 65536 rows % 2^65536
      = 2^65536-1 := by decide +kernel

#print axioms W49.GeometricPilot.mask_65536

end W49.GeometricPilot

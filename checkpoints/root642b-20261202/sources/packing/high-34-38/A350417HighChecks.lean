module
public import AvailKernel
@[expose] public section
namespace A350417.Event.Numeric.High

/-! Exact vertical schedule checks for OEIS A350417 at widths 34 through 38.
The residual target after a full-width square is a(n) + 1 - n. Each listed
trace uses the time and binary side-length mask of every batch in order. -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width34 :
    Avail.check 34 50 (34+1) 0 34 (2^34-2) 0
      [[(0, 1064960), (14, 544), (19, 18), (20, 262152), (23, 65536), (38, 2176), (39, 1088), (45, 8192), (49, 2097152)], [(0, 1064960), (14, 544), (19, 18), (20, 262152), (23, 65536), (38, 2176), (39, 1088), (45, 8192), (49, 524292)], [(0, 557056), (15, 384), (19, 4120), (22, 514), (23, 8192), (31, 65568), (36, 262144), (47, 1088)]] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width35 :
    Avail.check 35 62 (35+1) 0 35 (2^35-2) 0
      [[(0, 589824), (16, 2080), (19, 772), (21, 128), (27, 262146), (28, 131072), (45, 2113536), (59, 1040)], [(0, 589824), (16, 2080), (19, 772), (21, 128), (27, 262146), (28, 131072), (45, 1081344), (60, 4104)], [(0, 393216), (17, 65538), (18, 524288), (33, 640), (37, 2088), (40, 1024), (42, 320), (48, 32772), (50, 1048576)], [(0, 393216), (17, 65538), (18, 524288), (33, 640), (37, 2088), (40, 260), (42, 1088), (48, 2097168), (52, 16384)], [(0, 393216), (17, 642), (18, 2304), (24, 36), (26, 524288), (29, 65536), (45, 2113536), (59, 1040)], [(0, 393216), (17, 642), (18, 2304), (24, 36), (26, 524288), (29, 65536), (45, 1081344), (60, 4104)], [(0, 393216), (17, 642), (18, 2304), (24, 36), (26, 65544), (29, 524288), (42, 1088), (48, 2097168), (52, 16384)]] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width36 :
    Avail.check 36 60 (36+1) 0 36 (2^36-2) 0
      [[(0, 1114112), (16, 2080), (20, 524290), (21, 64), (27, 131072), (39, 4224), (44, 32772), (46, 512), (51, 272), (55, 8192), (59, 8388608)]] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width37 :
    Avail.check 37 72 (37+1) 0 37 (2^37-2) 0
      [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width38 :
    Avail.check 38 62 (38+1) 0 38 (2^38-2) 0
      [] = true := by
  decide +kernel

#print axioms width34
#print axioms width35
#print axioms width36
#print axioms width37
#print axioms width38
end A350417.Event.Numeric.High

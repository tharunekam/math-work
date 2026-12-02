module
public import A350417PackedEngine
@[expose] public section
namespace A350417.Event.Numeric.Middle

/-! For OEIS A350417, exact empty-terminal vertical schedule tests for widths 21 through 33.
For each width n, the residual target is a(n)+1-n after the full-width slab.
The theorem uses the generic on-the-fly atlas and the actual Boolean checker. -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width21 :
    check (fun F => entries (min (21-1) F) F) 21 27 (21+1) 0 21 (2^21-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width22 :
    check (fun F => entries (min (22-1) F) F) 22 25 (22+1) 0 22 (2^22-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width23 :
    check (fun F => entries (min (23-1) F) F) 23 39 (23+1) 0 23 (2^23-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width24 :
    check (fun F => entries (min (24-1) F) F) 24 28 (24+1) 0 24 (2^24-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width25 :
    check (fun F => entries (min (25-1) F) F) 25 49 (25+1) 0 25 (2^25-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width26 :
    check (fun F => entries (min (26-1) F) F) 26 31 (26+1) 0 26 (2^26-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width27 :
    check (fun F => entries (min (27-1) F) F) 27 37 (27+1) 0 27 (2^27-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width28 :
    check (fun F => entries (min (28-1) F) F) 28 34 (28+1) 0 28 (2^28-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width29 :
    check (fun F => entries (min (29-1) F) F) 29 43 (29+1) 0 29 (2^29-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width30 :
    check (fun F => entries (min (30-1) F) F) 30 42 (30+1) 0 30 (2^30-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width31 :
    check (fun F => entries (min (31-1) F) F) 31 52 (31+1) 0 31 (2^31-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width32 :
    check (fun F => entries (min (32-1) F) F) 32 51 (32+1) 0 32 (2^32-2) 0 [] = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
theorem width33 :
    check (fun F => entries (min (33-1) F) F) 33 58 (33+1) 0 33 (2^33-2) 0 [] = true := by
  decide +kernel

#print axioms width21
#print axioms width22
#print axioms width23
#print axioms width24
#print axioms width25
#print axioms width26
#print axioms width27
#print axioms width28
#print axioms width29
#print axioms width30
#print axioms width31
#print axioms width32
#print axioms width33
end A350417.Event.Numeric.Middle

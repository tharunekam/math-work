import W51SharpPrefix

namespace W51.SharpSplitCalibration
open W51.SharpPrefix

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem leaf120_0 : tree 6 15 13 120 0 3670=true := by decide +kernel
private theorem leaf120_1 : tree 6 14 14 4216 0 3661=true := by decide +kernel
private theorem leaf120_2 : tree 6 14 14 12408 0 3661=true := by decide +kernel
private theorem join120_0 : tree 6 15 13 4216 0 3670=true :=
  merge (d := 6) (f := 14) (k := 13) (p := 4216) (old := 0) (next := 3670) leaf120_1 leaf120_2
private theorem join120_1 : tree 6 16 12 120 0 3674=true :=
  merge (d := 6) (f := 15) (k := 12) (p := 120) (old := 0) (next := 3674) leaf120_0 join120_0
private theorem leaf120_3 : tree 6 16 12 2168 0 3674=true := by decide +kernel
private theorem join120_2 : tree 6 17 11 120 0 3681=true :=
  merge (d := 6) (f := 16) (k := 11) (p := 120) (old := 0) (next := 3681) join120_1 leaf120_3
private theorem leaf120_4 : tree 6 17 11 1144 0 3681=true := by decide +kernel
private theorem join120_3 : tree 6 18 10 120 0 3687=true :=
  merge (d := 6) (f := 17) (k := 10) (p := 120) (old := 0) (next := 3687) join120_2 leaf120_4
private theorem leaf120_5 : tree 6 18 10 632 0 3687=true := by decide +kernel
private theorem join120_4 : tree 6 19 9 120 0 3689=true :=
  merge (d := 6) (f := 18) (k := 9) (p := 120) (old := 0) (next := 3689) join120_3 leaf120_5
private theorem leaf120_6 : tree 6 19 9 376 0 3689=true := by decide +kernel
private theorem join120_5 : tree 6 20 8 120 0 3690=true :=
  merge (d := 6) (f := 19) (k := 8) (p := 120) (old := 0) (next := 3690) join120_4 leaf120_6
private theorem leaf120_7 : tree 6 19 9 248 0 3689=true := by decide +kernel
private theorem leaf120_8 : tree 6 18 10 504 0 3687=true := by decide +kernel
private theorem leaf120_9 : tree 6 18 10 1016 0 3687=true := by decide +kernel
private theorem join120_6 : tree 6 19 9 504 0 3689=true :=
  merge (d := 6) (f := 18) (k := 9) (p := 504) (old := 0) (next := 3689) leaf120_8 leaf120_9
private theorem join120_7 : tree 6 20 8 248 0 3690=true :=
  merge (d := 6) (f := 19) (k := 8) (p := 248) (old := 0) (next := 3690) leaf120_7 join120_6
private theorem join120_8 : tree 6 21 7 120 0 3690=true :=
  merge (d := 6) (f := 20) (k := 7) (p := 120) (old := 0) (next := 3690) join120_5 join120_7

theorem split120 : family 120=true := join120_8

#print axioms split120
end W51.SharpSplitCalibration

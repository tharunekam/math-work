import RamseyTableCertificate

/-! Ramsey upper bounds from separate ordered edge caps and the integer degree interval. -/

namespace Erdos77TableBounds

open Erdos77Table

theorem r3_3 : SimpleGraph.classicalRamsey 3 3 ≤ 6 := by
  exact le_of_degree_caps 3 3 6 3 3 (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 3) (Erdos77Certificate.classicalRamsey_two_le 3) (by decide)

theorem r3_4 : SimpleGraph.classicalRamsey 3 4 ≤ 9 := by
  apply le_of_square_gap 3 4 9 4 6 1 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 4) r3_3 (Erdos77Certificate.classicalRamsey_one_le 4) (Erdos77Certificate.classicalRamsey_two_le 3)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r4_3 : SimpleGraph.classicalRamsey 4 3 ≤ 9 := by
  apply le_of_square_gap 4 3 9 6 4 3 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_3 (Erdos77Certificate.classicalRamsey_two_le 4) (Erdos77Certificate.classicalRamsey_two_le 3) (Erdos77Certificate.classicalRamsey_one_le 4)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r3_5 : SimpleGraph.classicalRamsey 3 5 ≤ 14 := by
  exact le_of_degree_caps 3 5 14 5 9 (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 5) r4_3 (by decide)

theorem r4_4 : SimpleGraph.classicalRamsey 4 4 ≤ 18 := by
  exact le_of_degree_caps 4 4 18 9 9 (by decide) (by decide) (by decide)
    r3_4 r3_4 (by decide)

theorem r5_3 : SimpleGraph.classicalRamsey 5 3 ≤ 14 := by
  exact le_of_degree_caps 5 3 14 9 5 (by decide) (by decide) (by decide)
    r4_3 (Erdos77Certificate.classicalRamsey_two_le 5) (by decide)

theorem r3_6 : SimpleGraph.classicalRamsey 3 6 ≤ 19 := by
  apply le_of_square_gap 3 6 19 6 14 1 9 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 6) r5_3 (Erdos77Certificate.classicalRamsey_one_le 6) r4_3
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r4_5 : SimpleGraph.classicalRamsey 4 5 ≤ 30 := by
  apply le_of_square_gap 4 5 30 14 18 5 9 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_5 r4_4 (Erdos77Certificate.classicalRamsey_two_le 5) r3_4
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_4 : SimpleGraph.classicalRamsey 5 4 ≤ 30 := by
  apply le_of_square_gap 5 4 30 18 14 9 5 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_4 r3_5 r3_4 (Erdos77Certificate.classicalRamsey_two_le 5)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_3 : SimpleGraph.classicalRamsey 6 3 ≤ 19 := by
  apply le_of_square_gap 6 3 19 14 6 9 1 16
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_3 (Erdos77Certificate.classicalRamsey_two_le 6) r4_3 (Erdos77Certificate.classicalRamsey_one_le 6)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r3_7 : SimpleGraph.classicalRamsey 3 7 ≤ 26 := by
  exact le_of_degree_caps 3 7 26 7 19 (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 7) r6_3 (by decide)

theorem r4_6 : SimpleGraph.classicalRamsey 4 6 ≤ 48 := by
  apply le_of_square_gap 4 6 48 19 30 6 18 21
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_6 r5_4 (Erdos77Certificate.classicalRamsey_two_le 6) r4_4
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_5 : SimpleGraph.classicalRamsey 5 5 ≤ 58 := by
  apply le_of_square_gap 5 5 58 30 30 14 14 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_5 r4_5 r3_5 r3_5
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_4 : SimpleGraph.classicalRamsey 6 4 ≤ 48 := by
  apply le_of_square_gap 6 4 48 30 19 18 6 21
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_4 r3_6 r4_4 (Erdos77Certificate.classicalRamsey_two_le 6)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_3 : SimpleGraph.classicalRamsey 7 3 ≤ 26 := by
  exact le_of_degree_caps 7 3 26 19 7 (by decide) (by decide) (by decide)
    r6_3 (Erdos77Certificate.classicalRamsey_two_le 7) (by decide)

theorem r3_8 : SimpleGraph.classicalRamsey 3 8 ≤ 33 := by
  apply le_of_square_gap 3 8 33 8 26 1 19 36
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 8) r7_3 (Erdos77Certificate.classicalRamsey_one_le 8) r6_3
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r4_7 : SimpleGraph.classicalRamsey 4 7 ≤ 72 := by
  apply le_of_square_gap 4 7 72 26 48 7 30 40
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_7 r6_4 (Erdos77Certificate.classicalRamsey_two_le 7) r5_4
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_6 : SimpleGraph.classicalRamsey 5 6 ≤ 100 := by
  apply le_of_square_gap 5 6 100 48 58 19 30 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_6 r5_5 r3_6 r4_5
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_5 : SimpleGraph.classicalRamsey 6 5 ≤ 100 := by
  apply le_of_square_gap 6 5 100 58 48 30 19 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_5 r4_6 r4_5 r3_6
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_4 : SimpleGraph.classicalRamsey 7 4 ≤ 72 := by
  apply le_of_square_gap 7 4 72 48 26 30 7 40
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_4 r3_7 r5_4 (Erdos77Certificate.classicalRamsey_two_le 7)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_3 : SimpleGraph.classicalRamsey 8 3 ≤ 33 := by
  apply le_of_square_gap 8 3 33 26 8 19 1 36
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_3 (Erdos77Certificate.classicalRamsey_two_le 8) r6_3 (Erdos77Certificate.classicalRamsey_one_le 8)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r3_9 : SimpleGraph.classicalRamsey 3 9 ≤ 42 := by
  exact le_of_degree_caps 3 9 42 9 33 (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 9) r8_3 (by decide)

theorem r4_8 : SimpleGraph.classicalRamsey 4 8 ≤ 102 := by
  apply le_of_square_gap 4 8 102 33 72 8 48 71
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_8 r7_4 (Erdos77Certificate.classicalRamsey_two_le 8) r6_4
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_7 : SimpleGraph.classicalRamsey 5 7 ≤ 168 := by
  apply le_of_square_gap 5 7 168 72 100 26 58 43
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_7 r6_5 r3_7 r5_5
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_6 : SimpleGraph.classicalRamsey 6 6 ≤ 194 := by
  apply le_of_square_gap 6 6 194 100 100 48 48 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_6 r5_6 r4_6 r4_6
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_5 : SimpleGraph.classicalRamsey 7 5 ≤ 168 := by
  apply le_of_square_gap 7 5 168 100 72 58 26 43
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_5 r4_7 r5_5 r3_7
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_4 : SimpleGraph.classicalRamsey 8 4 ≤ 102 := by
  apply le_of_square_gap 8 4 102 72 33 48 8 71
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_4 r3_8 r6_4 (Erdos77Certificate.classicalRamsey_two_le 8)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_3 : SimpleGraph.classicalRamsey 9 3 ≤ 42 := by
  exact le_of_degree_caps 9 3 42 33 9 (by decide) (by decide) (by decide)
    r8_3 (Erdos77Certificate.classicalRamsey_two_le 9) (by decide)

theorem r3_10 : SimpleGraph.classicalRamsey 3 10 ≤ 51 := by
  apply le_of_square_gap 3 10 51 10 42 1 33 64
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (Erdos77Certificate.classicalRamsey_two_le 10) r9_3 (Erdos77Certificate.classicalRamsey_one_le 10) r8_3
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r4_9 : SimpleGraph.classicalRamsey 4 9 ≤ 142 := by
  apply le_of_square_gap 4 9 142 42 102 9 72 114
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_9 r8_4 (Erdos77Certificate.classicalRamsey_two_le 9) r7_4
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_8 : SimpleGraph.classicalRamsey 5 8 ≤ 260 := by
  apply le_of_square_gap 5 8 260 102 168 33 100 104
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_8 r7_5 r3_8 r6_5
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_7 : SimpleGraph.classicalRamsey 6 7 ≤ 346 := by
  apply le_of_square_gap 6 7 346 168 194 72 100 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_7 r6_6 r4_7 r5_6
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_6 : SimpleGraph.classicalRamsey 7 6 ≤ 346 := by
  apply le_of_square_gap 7 6 346 194 168 100 72 5
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_6 r5_7 r5_6 r4_7
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_5 : SimpleGraph.classicalRamsey 8 5 ≤ 260 := by
  apply le_of_square_gap 8 5 260 168 102 100 33 104
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_5 r4_8 r6_5 r3_8
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_4 : SimpleGraph.classicalRamsey 9 4 ≤ 142 := by
  apply le_of_square_gap 9 4 142 102 42 72 9 114
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_4 r3_9 r7_4 (Erdos77Certificate.classicalRamsey_two_le 9)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_3 : SimpleGraph.classicalRamsey 10 3 ≤ 51 := by
  apply le_of_square_gap 10 3 51 42 10 33 1 64
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_3 (Erdos77Certificate.classicalRamsey_two_le 10) r8_3 (Erdos77Certificate.classicalRamsey_one_le 10)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r4_10 : SimpleGraph.classicalRamsey 4 10 ≤ 189 := by
  apply le_of_square_gap 4 10 189 51 142 10 102 172
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_10 r9_4 (Erdos77Certificate.classicalRamsey_two_le 10) r8_4
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_9 : SimpleGraph.classicalRamsey 5 9 ≤ 397 := by
  apply le_of_square_gap 5 9 397 142 260 42 168 216
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_9 r8_5 r3_9 r7_5
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_8 : SimpleGraph.classicalRamsey 6 8 ≤ 590 := by
  apply le_of_square_gap 6 8 590 260 346 102 194 121
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_8 r7_6 r4_8 r6_6
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_7 : SimpleGraph.classicalRamsey 7 7 ≤ 674 := by
  apply le_of_square_gap 7 7 674 346 346 168 168 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_7 r6_7 r5_7 r5_7
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_6 : SimpleGraph.classicalRamsey 8 6 ≤ 590 := by
  apply le_of_square_gap 8 6 590 346 260 194 102 121
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_6 r5_8 r6_6 r4_8
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_5 : SimpleGraph.classicalRamsey 9 5 ≤ 397 := by
  apply le_of_square_gap 9 5 397 260 142 168 42 216
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_5 r4_9 r7_5 r3_9
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_4 : SimpleGraph.classicalRamsey 10 4 ≤ 189 := by
  apply le_of_square_gap 10 4 189 142 51 102 10 172
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_4 r3_10 r8_4 (Erdos77Certificate.classicalRamsey_two_le 10)
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r5_10 : SimpleGraph.classicalRamsey 5 10 ≤ 570 := by
  apply le_of_square_gap 5 10 570 189 397 51 260 370
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_10 r9_5 r3_10 r8_5
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_9 : SimpleGraph.classicalRamsey 6 9 ≤ 961 := by
  apply le_of_square_gap 6 9 961 397 590 142 346 300
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_9 r8_6 r4_9 r7_6
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_8 : SimpleGraph.classicalRamsey 7 8 ≤ 1215 := by
  apply le_of_square_gap 7 8 1215 590 674 260 346 22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_8 r7_7 r5_8 r6_7
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_7 : SimpleGraph.classicalRamsey 8 7 ≤ 1215 := by
  apply le_of_square_gap 8 7 1215 674 590 346 260 22
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_7 r6_8 r6_7 r5_8
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_6 : SimpleGraph.classicalRamsey 9 6 ≤ 961 := by
  apply le_of_square_gap 9 6 961 590 397 346 142 300
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_6 r5_9 r7_6 r4_9
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_5 : SimpleGraph.classicalRamsey 10 5 ≤ 570 := by
  apply le_of_square_gap 10 5 570 397 189 260 51 370
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_5 r4_10 r8_5 r3_10
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r6_10 : SimpleGraph.classicalRamsey 6 10 ≤ 1496 := by
  apply le_of_square_gap 6 10 1496 570 961 189 590 670
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_10 r9_6 r4_10 r8_6
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_9 : SimpleGraph.classicalRamsey 7 9 ≤ 2135 := by
  apply le_of_square_gap 7 9 2135 961 1215 397 674 365
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_9 r8_7 r5_9 r7_7
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_8 : SimpleGraph.classicalRamsey 8 8 ≤ 2362 := by
  apply le_of_square_gap 8 8 2362 1215 1215 590 590 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_8 r7_8 r6_8 r6_8
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_7 : SimpleGraph.classicalRamsey 9 7 ≤ 2135 := by
  apply le_of_square_gap 9 7 2135 1215 961 674 397 365
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_7 r6_9 r7_7 r5_9
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_6 : SimpleGraph.classicalRamsey 10 6 ≤ 1496 := by
  apply le_of_square_gap 10 6 1496 961 570 590 189 670
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_6 r5_10 r8_6 r4_10
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r7_10 : SimpleGraph.classicalRamsey 7 10 ≤ 3525 := by
  apply le_of_square_gap 7 10 3525 1496 2135 570 1215 957
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_10 r9_7 r5_10 r8_7
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_9 : SimpleGraph.classicalRamsey 8 9 ≤ 4358 := by
  apply le_of_square_gap 8 9 4358 2135 2362 961 1215 13
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_9 r8_8 r6_9 r7_8
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_8 : SimpleGraph.classicalRamsey 9 8 ≤ 4358 := by
  apply le_of_square_gap 9 8 4358 2362 2135 1215 961 13
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_8 r7_9 r7_8 r6_9
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_7 : SimpleGraph.classicalRamsey 10 7 ≤ 3525 := by
  apply le_of_square_gap 10 7 3525 2135 1496 1215 570 957
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_7 r6_10 r8_7 r5_10
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r8_10 : SimpleGraph.classicalRamsey 8 10 ≤ 7699 := by
  apply le_of_square_gap 8 10 7699 3525 4358 1496 2362 1084
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_10 r9_8 r6_10 r8_8
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_9 : SimpleGraph.classicalRamsey 9 9 ≤ 8542 := by
  apply le_of_square_gap 9 9 8542 4358 4358 2135 2135 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_9 r8_9 r7_9 r7_9
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_8 : SimpleGraph.classicalRamsey 10 8 ≤ 7699 := by
  apply le_of_square_gap 10 8 7699 4358 3525 2362 1496 1084
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_8 r7_10 r8_8 r6_10
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r9_10 : SimpleGraph.classicalRamsey 9 10 ≤ 15780 := by
  apply le_of_square_gap 9 10 15780 7699 8542 3525 4358 316
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_10 r9_9 r7_10 r8_9
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_9 : SimpleGraph.classicalRamsey 10 9 ≤ 15780 := by
  apply le_of_square_gap 10 9 15780 8542 7699 4358 3525 316
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_9 r8_10 r8_9 r7_10
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

theorem r10_10 : SimpleGraph.classicalRamsey 10 10 ≤ 30798 := by
  apply le_of_square_gap 10 10 30798 15780 15780 7699 7699 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_10 r9_10 r8_10 r8_10
  · rintro d e ⟨hd,he,hs⟩
    omega
  · decide

end Erdos77TableBounds

#print axioms Erdos77TableBounds.r3_3
#print axioms Erdos77TableBounds.r3_4
#print axioms Erdos77TableBounds.r4_3
#print axioms Erdos77TableBounds.r3_5
#print axioms Erdos77TableBounds.r4_4
#print axioms Erdos77TableBounds.r5_3
#print axioms Erdos77TableBounds.r3_6
#print axioms Erdos77TableBounds.r4_5
#print axioms Erdos77TableBounds.r5_4
#print axioms Erdos77TableBounds.r6_3
#print axioms Erdos77TableBounds.r3_7
#print axioms Erdos77TableBounds.r4_6
#print axioms Erdos77TableBounds.r5_5
#print axioms Erdos77TableBounds.r6_4
#print axioms Erdos77TableBounds.r7_3
#print axioms Erdos77TableBounds.r3_8
#print axioms Erdos77TableBounds.r4_7
#print axioms Erdos77TableBounds.r5_6
#print axioms Erdos77TableBounds.r6_5
#print axioms Erdos77TableBounds.r7_4
#print axioms Erdos77TableBounds.r8_3
#print axioms Erdos77TableBounds.r3_9
#print axioms Erdos77TableBounds.r4_8
#print axioms Erdos77TableBounds.r5_7
#print axioms Erdos77TableBounds.r6_6
#print axioms Erdos77TableBounds.r7_5
#print axioms Erdos77TableBounds.r8_4
#print axioms Erdos77TableBounds.r9_3
#print axioms Erdos77TableBounds.r3_10
#print axioms Erdos77TableBounds.r4_9
#print axioms Erdos77TableBounds.r5_8
#print axioms Erdos77TableBounds.r6_7
#print axioms Erdos77TableBounds.r7_6
#print axioms Erdos77TableBounds.r8_5
#print axioms Erdos77TableBounds.r9_4
#print axioms Erdos77TableBounds.r10_3
#print axioms Erdos77TableBounds.r4_10
#print axioms Erdos77TableBounds.r5_9
#print axioms Erdos77TableBounds.r6_8
#print axioms Erdos77TableBounds.r7_7
#print axioms Erdos77TableBounds.r8_6
#print axioms Erdos77TableBounds.r9_5
#print axioms Erdos77TableBounds.r10_4
#print axioms Erdos77TableBounds.r5_10
#print axioms Erdos77TableBounds.r6_9
#print axioms Erdos77TableBounds.r7_8
#print axioms Erdos77TableBounds.r8_7
#print axioms Erdos77TableBounds.r9_6
#print axioms Erdos77TableBounds.r10_5
#print axioms Erdos77TableBounds.r6_10
#print axioms Erdos77TableBounds.r7_9
#print axioms Erdos77TableBounds.r8_8
#print axioms Erdos77TableBounds.r9_7
#print axioms Erdos77TableBounds.r10_6
#print axioms Erdos77TableBounds.r7_10
#print axioms Erdos77TableBounds.r8_9
#print axioms Erdos77TableBounds.r9_8
#print axioms Erdos77TableBounds.r10_7
#print axioms Erdos77TableBounds.r8_10
#print axioms Erdos77TableBounds.r9_9
#print axioms Erdos77TableBounds.r10_8
#print axioms Erdos77TableBounds.r9_10
#print axioms Erdos77TableBounds.r10_9
#print axioms Erdos77TableBounds.r10_10

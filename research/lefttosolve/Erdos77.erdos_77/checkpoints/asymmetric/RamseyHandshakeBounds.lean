import RamseyTableBounds
import RamseyHandshakeCertificate

/-! Ramsey upper bounds using the parity of degrees in an odd-order graph. -/

namespace Erdos77HandshakeBounds

open Erdos77Table Erdos77Handshake

theorem r3_3 : SimpleGraph.classicalRamsey 3 3 ≤ 6 := by
  exact Erdos77TableBounds.r3_3

theorem r3_4 : SimpleGraph.classicalRamsey 3 4 ≤ 9 := by
  exact Erdos77TableBounds.r3_4

theorem r4_3 : SimpleGraph.classicalRamsey 4 3 ≤ 9 := by
  exact Erdos77TableBounds.r4_3

theorem r3_5 : SimpleGraph.classicalRamsey 3 5 ≤ 14 := by
  exact Erdos77TableBounds.r3_5

theorem r4_4 : SimpleGraph.classicalRamsey 4 4 ≤ 18 := by
  exact Erdos77TableBounds.r4_4

theorem r5_3 : SimpleGraph.classicalRamsey 5 3 ≤ 14 := by
  exact Erdos77TableBounds.r5_3

theorem r3_6 : SimpleGraph.classicalRamsey 3 6 ≤ 19 := by
  exact Erdos77TableBounds.r3_6

theorem r4_5 : SimpleGraph.classicalRamsey 4 5 ≤ 30 := by
  exact Erdos77TableBounds.r4_5

theorem r5_4 : SimpleGraph.classicalRamsey 5 4 ≤ 30 := by
  exact Erdos77TableBounds.r5_4

theorem r6_3 : SimpleGraph.classicalRamsey 6 3 ≤ 19 := by
  exact Erdos77TableBounds.r6_3

theorem r3_7 : SimpleGraph.classicalRamsey 3 7 ≤ 26 := by
  exact Erdos77TableBounds.r3_7

theorem r4_6 : SimpleGraph.classicalRamsey 4 6 ≤ 48 := by
  exact Erdos77TableBounds.r4_6

theorem r5_5 : SimpleGraph.classicalRamsey 5 5 ≤ 58 := by
  exact Erdos77TableBounds.r5_5

theorem r6_4 : SimpleGraph.classicalRamsey 6 4 ≤ 48 := by
  exact Erdos77TableBounds.r6_4

theorem r7_3 : SimpleGraph.classicalRamsey 7 3 ≤ 26 := by
  exact Erdos77TableBounds.r7_3

theorem r3_8 : SimpleGraph.classicalRamsey 3 8 ≤ 33 := by
  exact Erdos77TableBounds.r3_8

theorem r4_7 : SimpleGraph.classicalRamsey 4 7 ≤ 71 := by
  apply le_of_even_gap 4 7 71 26 48 7 30 37 43
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_7 r6_4 (Erdos77Certificate.classicalRamsey_two_le 7) r5_4
  · rintro d e ⟨hd, he, hs⟩
    unfold signedGap
    omega
  · rintro d e ⟨hd, he, hs⟩ hEven
    unfold signedGap
    omega
  · decide

theorem r5_6 : SimpleGraph.classicalRamsey 5 6 ≤ 100 := by
  exact Erdos77TableBounds.r5_6

theorem r6_5 : SimpleGraph.classicalRamsey 6 5 ≤ 100 := by
  exact Erdos77TableBounds.r6_5

theorem r7_4 : SimpleGraph.classicalRamsey 7 4 ≤ 71 := by
  apply le_of_even_gap 7 4 71 48 26 30 7 37 43
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_4 r3_7 r5_4 (Erdos77Certificate.classicalRamsey_two_le 7)
  · rintro d e ⟨hd, he, hs⟩
    unfold signedGap
    omega
  · rintro d e ⟨hd, he, hs⟩ hEven
    unfold signedGap
    omega
  · decide

theorem r8_3 : SimpleGraph.classicalRamsey 8 3 ≤ 33 := by
  exact Erdos77TableBounds.r8_3

theorem r3_9 : SimpleGraph.classicalRamsey 3 9 ≤ 42 := by
  exact Erdos77TableBounds.r3_9

theorem r4_8 : SimpleGraph.classicalRamsey 4 8 ≤ 102 := by
  exact Erdos77TableBounds.r4_8

theorem r5_7 : SimpleGraph.classicalRamsey 5 7 ≤ 167 := by
  apply le_of_square_gap 5 7 167 71 100 26 58 46
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_7 r6_5 r3_7 r5_5
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r6_6 : SimpleGraph.classicalRamsey 6 6 ≤ 194 := by
  exact Erdos77TableBounds.r6_6

theorem r7_5 : SimpleGraph.classicalRamsey 7 5 ≤ 167 := by
  apply le_of_square_gap 7 5 167 100 71 58 26 46
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_5 r4_7 r5_5 r3_7
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_4 : SimpleGraph.classicalRamsey 8 4 ≤ 102 := by
  exact Erdos77TableBounds.r8_4

theorem r9_3 : SimpleGraph.classicalRamsey 9 3 ≤ 42 := by
  exact Erdos77TableBounds.r9_3

theorem r3_10 : SimpleGraph.classicalRamsey 3 10 ≤ 51 := by
  exact Erdos77TableBounds.r3_10

theorem r4_9 : SimpleGraph.classicalRamsey 4 9 ≤ 141 := by
  apply le_of_square_gap 4 9 141 42 102 9 71 112
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r3_9 r8_4 (Erdos77Certificate.classicalRamsey_two_le 9) r7_4
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r5_8 : SimpleGraph.classicalRamsey 5 8 ≤ 260 := by
  exact Erdos77TableBounds.r5_8

theorem r6_7 : SimpleGraph.classicalRamsey 6 7 ≤ 344 := by
  apply le_of_square_gap 6 7 344 167 194 71 100 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_7 r6_6 r4_7 r5_6
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r7_6 : SimpleGraph.classicalRamsey 7 6 ≤ 344 := by
  apply le_of_square_gap 7 6 344 194 167 100 71 4
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_6 r5_7 r5_6 r4_7
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_5 : SimpleGraph.classicalRamsey 8 5 ≤ 260 := by
  exact Erdos77TableBounds.r8_5

theorem r9_4 : SimpleGraph.classicalRamsey 9 4 ≤ 141 := by
  apply le_of_square_gap 9 4 141 102 42 71 9 112
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_4 r3_9 r7_4 (Erdos77Certificate.classicalRamsey_two_le 9)
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_3 : SimpleGraph.classicalRamsey 10 3 ≤ 51 := by
  exact Erdos77TableBounds.r10_3

theorem r4_10 : SimpleGraph.classicalRamsey 4 10 ≤ 189 := by
  exact Erdos77TableBounds.r4_10

theorem r5_9 : SimpleGraph.classicalRamsey 5 9 ≤ 394 := by
  apply le_of_square_gap 5 9 394 141 260 42 167 214
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r4_9 r8_5 r3_9 r7_5
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r6_8 : SimpleGraph.classicalRamsey 6 8 ≤ 590 := by
  exact Erdos77TableBounds.r6_8

theorem r7_7 : SimpleGraph.classicalRamsey 7 7 ≤ 670 := by
  apply le_of_square_gap 7 7 670 344 344 167 167 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_7 r6_7 r5_7 r5_7
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_6 : SimpleGraph.classicalRamsey 8 6 ≤ 590 := by
  exact Erdos77TableBounds.r8_6

theorem r9_5 : SimpleGraph.classicalRamsey 9 5 ≤ 394 := by
  apply le_of_square_gap 9 5 394 260 141 167 42 214
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_5 r4_9 r7_5 r3_9
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_4 : SimpleGraph.classicalRamsey 10 4 ≤ 189 := by
  exact Erdos77TableBounds.r10_4

theorem r5_10 : SimpleGraph.classicalRamsey 5 10 ≤ 570 := by
  exact Erdos77TableBounds.r5_10

theorem r6_9 : SimpleGraph.classicalRamsey 6 9 ≤ 955 := by
  apply le_of_square_gap 6 9 955 394 590 141 344 301
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r5_9 r8_6 r4_9 r7_6
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r7_8 : SimpleGraph.classicalRamsey 7 8 ≤ 1211 := by
  apply le_of_square_gap 7 8 1211 590 670 260 344 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_8 r7_7 r5_8 r6_7
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_7 : SimpleGraph.classicalRamsey 8 7 ≤ 1211 := by
  apply le_of_square_gap 8 7 1211 670 590 344 260 12
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_7 r6_8 r6_7 r5_8
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r9_6 : SimpleGraph.classicalRamsey 9 6 ≤ 955 := by
  apply le_of_square_gap 9 6 955 590 394 344 141 301
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_6 r5_9 r7_6 r4_9
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_5 : SimpleGraph.classicalRamsey 10 5 ≤ 570 := by
  exact Erdos77TableBounds.r10_5

theorem r6_10 : SimpleGraph.classicalRamsey 6 10 ≤ 1496 := by
  exact Erdos77TableBounds.r6_10

theorem r7_9 : SimpleGraph.classicalRamsey 7 9 ≤ 2121 := by
  apply le_of_square_gap 7 9 2121 955 1211 394 670 360
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_9 r8_7 r5_9 r7_7
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_8 : SimpleGraph.classicalRamsey 8 8 ≤ 2362 := by
  exact Erdos77TableBounds.r8_8

theorem r9_7 : SimpleGraph.classicalRamsey 9 7 ≤ 2121 := by
  apply le_of_square_gap 9 7 2121 1211 955 670 394 360
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_7 r6_9 r7_7 r5_9
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_6 : SimpleGraph.classicalRamsey 10 6 ≤ 1496 := by
  exact Erdos77TableBounds.r10_6

theorem r7_10 : SimpleGraph.classicalRamsey 7 10 ≤ 3519 := by
  apply le_of_square_gap 7 10 3519 1496 2121 570 1211 943
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r6_10 r9_7 r5_10 r8_7
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_9 : SimpleGraph.classicalRamsey 8 9 ≤ 4338 := by
  apply le_of_square_gap 8 9 4338 2121 2362 955 1211 35
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_9 r8_8 r6_9 r7_8
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r9_8 : SimpleGraph.classicalRamsey 9 8 ≤ 4338 := by
  apply le_of_square_gap 9 8 4338 2362 2121 1211 955 35
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_8 r7_9 r7_8 r6_9
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_7 : SimpleGraph.classicalRamsey 10 7 ≤ 3519 := by
  apply le_of_square_gap 10 7 3519 2121 1496 1211 570 943
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_7 r6_10 r8_7 r5_10
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r8_10 : SimpleGraph.classicalRamsey 8 10 ≤ 7697 := by
  apply le_of_square_gap 8 10 7697 3519 4338 1496 2362 1114
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r7_10 r9_8 r6_10 r8_8
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r9_9 : SimpleGraph.classicalRamsey 9 9 ≤ 8486 := by
  apply le_of_square_gap 9 9 8486 4338 4338 2121 2121 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_9 r8_9 r7_9 r7_9
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_8 : SimpleGraph.classicalRamsey 10 8 ≤ 7697 := by
  apply le_of_square_gap 10 8 7697 4338 3519 2362 1496 1114
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_8 r7_10 r8_8 r6_10
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r9_10 : SimpleGraph.classicalRamsey 9 10 ≤ 15729 := by
  apply le_of_square_gap 9 10 15729 7697 8486 3519 4338 189
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r8_10 r9_9 r7_10 r8_9
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_9 : SimpleGraph.classicalRamsey 10 9 ≤ 15729 := by
  apply le_of_square_gap 10 9 15729 8486 7697 4338 3519 189
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_9 r8_10 r8_9 r7_10
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

theorem r10_10 : SimpleGraph.classicalRamsey 10 10 ≤ 30790 := by
  apply le_of_square_gap 10 10 30790 15729 15729 7697 7697 3
    (by decide) (by decide) (by decide) (by decide) (by decide)
    r9_10 r9_10 r8_10 r8_10
  · rintro d e ⟨hd, he, hs⟩
    omega
  · decide

end Erdos77HandshakeBounds

#print axioms Erdos77HandshakeBounds.r3_3
#print axioms Erdos77HandshakeBounds.r3_4
#print axioms Erdos77HandshakeBounds.r4_3
#print axioms Erdos77HandshakeBounds.r3_5
#print axioms Erdos77HandshakeBounds.r4_4
#print axioms Erdos77HandshakeBounds.r5_3
#print axioms Erdos77HandshakeBounds.r3_6
#print axioms Erdos77HandshakeBounds.r4_5
#print axioms Erdos77HandshakeBounds.r5_4
#print axioms Erdos77HandshakeBounds.r6_3
#print axioms Erdos77HandshakeBounds.r3_7
#print axioms Erdos77HandshakeBounds.r4_6
#print axioms Erdos77HandshakeBounds.r5_5
#print axioms Erdos77HandshakeBounds.r6_4
#print axioms Erdos77HandshakeBounds.r7_3
#print axioms Erdos77HandshakeBounds.r3_8
#print axioms Erdos77HandshakeBounds.r4_7
#print axioms Erdos77HandshakeBounds.r5_6
#print axioms Erdos77HandshakeBounds.r6_5
#print axioms Erdos77HandshakeBounds.r7_4
#print axioms Erdos77HandshakeBounds.r8_3
#print axioms Erdos77HandshakeBounds.r3_9
#print axioms Erdos77HandshakeBounds.r4_8
#print axioms Erdos77HandshakeBounds.r5_7
#print axioms Erdos77HandshakeBounds.r6_6
#print axioms Erdos77HandshakeBounds.r7_5
#print axioms Erdos77HandshakeBounds.r8_4
#print axioms Erdos77HandshakeBounds.r9_3
#print axioms Erdos77HandshakeBounds.r3_10
#print axioms Erdos77HandshakeBounds.r4_9
#print axioms Erdos77HandshakeBounds.r5_8
#print axioms Erdos77HandshakeBounds.r6_7
#print axioms Erdos77HandshakeBounds.r7_6
#print axioms Erdos77HandshakeBounds.r8_5
#print axioms Erdos77HandshakeBounds.r9_4
#print axioms Erdos77HandshakeBounds.r10_3
#print axioms Erdos77HandshakeBounds.r4_10
#print axioms Erdos77HandshakeBounds.r5_9
#print axioms Erdos77HandshakeBounds.r6_8
#print axioms Erdos77HandshakeBounds.r7_7
#print axioms Erdos77HandshakeBounds.r8_6
#print axioms Erdos77HandshakeBounds.r9_5
#print axioms Erdos77HandshakeBounds.r10_4
#print axioms Erdos77HandshakeBounds.r5_10
#print axioms Erdos77HandshakeBounds.r6_9
#print axioms Erdos77HandshakeBounds.r7_8
#print axioms Erdos77HandshakeBounds.r8_7
#print axioms Erdos77HandshakeBounds.r9_6
#print axioms Erdos77HandshakeBounds.r10_5
#print axioms Erdos77HandshakeBounds.r6_10
#print axioms Erdos77HandshakeBounds.r7_9
#print axioms Erdos77HandshakeBounds.r8_8
#print axioms Erdos77HandshakeBounds.r9_7
#print axioms Erdos77HandshakeBounds.r10_6
#print axioms Erdos77HandshakeBounds.r7_10
#print axioms Erdos77HandshakeBounds.r8_9
#print axioms Erdos77HandshakeBounds.r9_8
#print axioms Erdos77HandshakeBounds.r10_7
#print axioms Erdos77HandshakeBounds.r8_10
#print axioms Erdos77HandshakeBounds.r9_9
#print axioms Erdos77HandshakeBounds.r10_8
#print axioms Erdos77HandshakeBounds.r9_10
#print axioms Erdos77HandshakeBounds.r10_9
#print axioms Erdos77HandshakeBounds.r10_10

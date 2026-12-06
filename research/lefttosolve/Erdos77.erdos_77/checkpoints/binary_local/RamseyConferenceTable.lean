import RamseyConferenceOrder
import RamseyHandshakeBounds

namespace Erdos77RowBalls

/-- The classical conference-order obstruction improves four entries of
the finite table obtained from degrees and the handshaking lemma.
The off-diagonal inputs are established in RamseyHandshakeBounds. -/
theorem diagonalRamsey_conference_table :
    SimpleGraph.diagonalRamsey 5 ≤ 57 ∧
    SimpleGraph.diagonalRamsey 7 ≤ 669 ∧
    SimpleGraph.diagonalRamsey 8 ≤ 2361 ∧
    SimpleGraph.diagonalRamsey 10 ≤ 30789 := by
  obtain ⟨five, eight, _⟩ := numerical_two_square_improvements
  have seven : SimpleGraph.diagonalRamsey 7 ≤ 669 :=
    diagonalRamsey_bound_of_two_square_obstruction 7 167 (by decide) (by decide)
      Erdos77HandshakeBounds.r5_7
      (no_rational_two_squares_of_single_factor (p := 3) (m := 223)
        (by decide) (by decide) (by decide))
  have ten : SimpleGraph.diagonalRamsey 10 ≤ 30789 :=
    diagonalRamsey_bound_of_two_square_obstruction 10 7697 (by decide) (by decide)
      Erdos77HandshakeBounds.r8_10
      (no_rational_two_squares_of_single_factor (p := 11) (m := 2799)
        (by decide) (by decide) (by decide))
  exact ⟨five Erdos77HandshakeBounds.r3_5, seven, eight Erdos77HandshakeBounds.r6_8, ten⟩

end Erdos77RowBalls

#print axioms Erdos77RowBalls.diagonalRamsey_conference_table

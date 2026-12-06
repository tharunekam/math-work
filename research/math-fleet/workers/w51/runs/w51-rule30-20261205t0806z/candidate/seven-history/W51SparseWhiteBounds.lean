import W51SparseWhiteArrival
import W51SmallBlockWave

/-! Short-pulse specializations of the black-wall arrival bound. -/
namespace W51.SparseWhiteBounds
open W51.SevenHistory W51.ExtremalWave W51.SparseWhiteExtremal W51.ResetExtremalCost

theorem three (short : W51.MovingPair.FiniteLaw)
    (last : maximum 9=78 ∧ maximum 10=87) : whiteSpan 3=94 := by
  have b9 := (W51.SmallBlockWave.last_budgets short last).1
  change whiteSpan 2+budget (whiteSpan 2/4+1)=94
  rw [first_two.2]
  change 32+budget 9=94
  omega

theorem four_five_six (short : W51.MovingPair.FiniteLaw)
    (last : maximum 9=78 ∧ maximum 10=87) (law : W51.RefinedPairTransfer.FiniteLaw) :
    whiteSpan 4≤254 ∧ whiteSpan 5≤672 ∧ whiteSpan 6≤1768 := by
  have h3 := three short last
  have h4 : whiteSpan 4≤254 := span_step law 3 94 (by omega)
  have h5 : whiteSpan 5≤672 := span_step law 4 254 h4
  have h6 : whiteSpan 6≤1768 := span_step law 5 672 h5
  exact ⟨h4,h5,h6⟩

theorem period_three_white (short : W51.MovingPair.FiniteLaw)
    (last : maximum 9=78 ∧ maximum 10=87)
    (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T P : Nat) (positive : 0<P) (clock : ∀ t, T≤t → s (t+P) 0=s t 0)
    (white : count (fun t => s t 0) T P=3) : P≤94 := by
  have size := period_le_white_span s start update T P positive clock
  rwa [white,three short last] at size

#print axioms first_two
#print axioms three
#print axioms budget_cap
#print axioms span_step
#print axioms four_five_six
#print axioms period_three_white
end W51.SparseWhiteBounds

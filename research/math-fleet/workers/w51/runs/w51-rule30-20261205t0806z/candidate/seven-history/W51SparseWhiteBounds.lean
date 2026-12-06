import W51SparseWhiteExtremal
import W51SmallBlockWave
import W51RefinedPairTransfer

/-! Quantitative specializations of the sponsor's sparse-white
period recurrence using the exact nine-reset cost and the adaptive
169/20 arrival bound. -/
namespace W51.SparseWhiteBounds
open W51.SevenHistory W51.ExtremalWave W51.SparseWhiteExtremal W51.ResetExtremalCost

private theorem budget_next {j old cost : Nat} (prev : budget j=old)
    (atStep : maximum (j+1)=cost) :
    budget (j+1)=(if old≤cost-2*j then cost-2*j else old) := by
  simp only [budget,prev,atStep]

theorem first_two : whiteSpan 1=9 ∧ whiteSpan 2=32 := by
  obtain ⟨c1,c2,c3⟩ := first_three
  have b1 : budget 1=9 := budget_next (j := 0) rfl c1
  have b2 : budget 2=16 := budget_next b1 c2
  have b3 : budget 3=23 := budget_next b2 c3
  have s1 : whiteSpan 1=9 := by
    change 0+budget 1=9
    omega
  refine ⟨s1,?_⟩
  change whiteSpan 1+budget (whiteSpan 1/4+1)=32
  rw [s1]
  change 9+budget 3=32
  omega

theorem three (short : W51.MovingPair.FiniteLaw)
    (last : maximum 9=78 ∧ maximum 10=87) : whiteSpan 3=94 := by
  have b9 := (W51.SmallBlockWave.last_budgets short last).1
  change whiteSpan 2+budget (whiteSpan 2/4+1)=94
  rw [first_two.2]
  change 32+budget 9=94
  omega

theorem budget_cap (law : W51.RefinedPairTransfer.FiniteLaw) (j : Nat) :
    budget j≤W51.RefinedPairArithmetic.budget j := by
  apply (budget_iff j _).2
  intro k earlier
  obtain ⟨s,update,wall,attains⟩ := physical_maximum (k+1)
  have first := W51.RefinedPairTransfer.deadline law s update 0 0 (fun t _ => wall t) (k+1)
  rw [attains,Nat.zero_add] at first
  exact Nat.le_trans first (W51.RefinedPairArithmetic.ready _ j k (Nat.le_refl _) earlier)

theorem span_step (law : W51.RefinedPairTransfer.FiniteLaw) (k high : Nat)
    (prior : whiteSpan k≤high) :
    whiteSpan (k+1)≤high+(129*(high/4+1)+122)/20 := by
  have order := budget_mono (whiteSpan k/4+1) (high/4+1) (by omega)
  have final := budget_cap law (high/4+1)
  change budget (high/4+1)≤(129*(high/4+1)+122)/20 at final
  rw [whiteSpan]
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

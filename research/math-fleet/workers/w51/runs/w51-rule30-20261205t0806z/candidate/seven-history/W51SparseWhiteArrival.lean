import W51SparseWhiteExtremal
import W51RefinedPairTransfer

/-! Exact small spans and uniform black-wall arrival costs for the sponsor's backward white-phase scan. -/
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

#print axioms first_two
#print axioms budget_cap
#print axioms span_step
end W51.SparseWhiteBounds

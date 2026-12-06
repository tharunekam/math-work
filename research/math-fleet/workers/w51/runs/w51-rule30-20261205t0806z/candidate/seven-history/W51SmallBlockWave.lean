import W51ExtremalWave
import W51ResetSmallMaxima
import W51ResetLanguage

/-! The physical extrema give exact readiness costs for the first ten
pulse depths. The period exclusion uses a white-ended black run. -/
namespace W51.SmallBlockWave
open W51.SevenHistory W51.BlackWave W51.ResetExtremalCost W51.ExtremalWave

private theorem extend_budget {j old cost : Nat} (prev : budget j=old)
    (atStep : maximum (j+1)=cost) :
    budget (j+1)=(if old≤cost-2*j then cost-2*j else old) := by
  simp only [budget,prev,atStep]

theorem last_budgets (law : W51.MovingPair.FiniteLaw)
    (last : maximum 9=78 ∧ maximum 10=87) : budget 9=62 ∧ budget 10=69 := by
  obtain ⟨c1,c2,c3⟩ := first_three
  obtain ⟨c5,c6,c7,c8⟩ := W51.ResetSmallMaxima.five_through_eight law
  have h1 : budget 1=9 := extend_budget (j := 0) rfl c1
  have h2 : budget 2=16 := extend_budget h1 c2
  have h3 : budget 3=23 := extend_budget h2 c3
  have h4 : budget 4=30 := extend_budget h3 W51.ResetSmallMaxima.four
  have h5 : budget 5=36 := extend_budget h4 c5
  have h6 : budget 6=43 := extend_budget h5 c6
  have h7 : budget 7=50 := extend_budget h6 c7
  have h8 : budget 8=56 := extend_budget h7 c8
  have h9 : budget 9=62 := extend_budget h8 last.1
  exact ⟨h9,extend_budget h9 last.2⟩

theorem excludes_short_tail (law : W51.MovingPair.FiniteLaw)
    (last : maximum 9=78 ∧ maximum 10=87) (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (T A P r : Nat) (onset : T≤A) (periodic : ∀ t, T≤t → s (t+P) 0=s t 0)
    (run : EndRun s A r 0) (proper : r<P)
    (enough : (62≤r ∧ P-r≤36) ∨ (69≤r ∧ P-r≤40)) : False := by
  have bounds := last_budgets law last
  rcases enough with small|large
  · apply W51.ExtremalWave.excludes s start update T A P r 9 onset periodic run proper
    · omega
    · omega
  · apply W51.ExtremalWave.excludes s start update T A P r 10 onset periodic run proper
    · omega
    · omega

#print axioms last_budgets
#print axioms excludes_short_tail
end W51.SmallBlockWave

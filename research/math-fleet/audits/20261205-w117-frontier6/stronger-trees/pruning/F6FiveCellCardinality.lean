import Init.Data.List.Count
import Init.Data.List.Lemmas

namespace Green17FrontierSix

/-- The eight hypotheses are the seven source-only forbidden triples and the shared forbidden pair. -/
theorem redCount_atMostTwo (a b c d e : Bool)
    (no_abc : ¬ (a = true ∧ b = true ∧ c = true))
    (no_abd : ¬ (a = true ∧ b = true ∧ d = true))
    (no_abe : ¬ (a = true ∧ b = true ∧ e = true))
    (no_acd : ¬ (a = true ∧ c = true ∧ d = true))
    (no_ace : ¬ (a = true ∧ c = true ∧ e = true))
    (no_de : ¬ (d = true ∧ e = true))
    (no_bcd : ¬ (b = true ∧ c = true ∧ d = true))
    (no_bce : ¬ (b = true ∧ c = true ∧ e = true))
    : [a,b,c,d,e].count true ≤ 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all

#print axioms redCount_atMostTwo
end Green17FrontierSix

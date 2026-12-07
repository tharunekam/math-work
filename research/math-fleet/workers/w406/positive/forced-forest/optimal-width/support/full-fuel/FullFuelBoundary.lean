import MathFleet.W406.FullFuel

/-! Along a full arithmetic history, any family containing the registered
root and empty at level zero loses a child at some concrete nonterminal
source. The original Bounds/Edges interface supplies the price cutoff at
such a crossing. -/
open Finset
namespace MathFleet.W406.FullFuel
open MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio

def Within (test : ℕ → List ℕ → Prop) : List ℕ → Prop
  | [] => False
  | p :: ps => test p ps ∨ Within test ps

def EdgeLoss (W : Position → Prop) (p : ℕ) (ps : List ℕ) : Prop :=
  ∃ (s : Position) (k j : ℕ) (U : Finset ℕ),
    Run s ps ∧ s.scale < twiceK s.threes s.support ∧
    p.Prime ∧ s.floor < p ∧ 0 < s.remaining ∧ j ≤ s.threes ∧ U ⊆ s.support ∧
    2^k * 3^j * (∏ r ∈ U, r) = p+1 ∧ W s ∧ ¬ W (next s p k j U)

private theorem plain {s : Position} {ps : List ℕ} (h : NonterminalPrefixes s ps) :
    Run s ps := by
  cases h with
  | root _ => exact .root
  | step _ run _ => exact run

private theorem strict {s : Position} {ps : List ℕ} (h : NonterminalPrefixes s ps) :
    s.scale < twiceK s.threes s.support := by
  cases h with
  | root h => exact h
  | step _ _ h => exact h

private theorem split_run {t : Position} {p : ℕ} {ps : List ℕ} (h : Run t (p :: ps)) :
    ∃ (s : Position) (k j : ℕ) (U : Finset ℕ),
      Run s ps ∧ p.Prime ∧ s.floor < p ∧ 0 < s.remaining ∧
      j ≤ s.threes ∧ U ⊆ s.support ∧
      2^k * 3^j * (∏ r ∈ U, r) = p+1 ∧ next s p k j U = t := by
  cases h with
  | step earlier prime above fuel available sub factor =>
    exact ⟨_,_,_,_,earlier,prime,above,fuel,available,sub,factor,rfl⟩

theorem boundary_of_lost {W : Position → Prop} (root : W start)
    {t : Position} {ps : List ℕ} (h : NonterminalPrefixes t ps) (lost : ¬ W t) :
    Within (EdgeLoss W) ps := by
  classical
  induction h with
  | root _ => exact (lost root).elim
  | @step s ps p k j U before run _ ih =>
    by_cases live : W s
    · left
      obtain ⟨s',a,b,V,prefix,prime,above,fuel,resources,sub,factor,target⟩ := split_run run
      have same : s' = s := prefix.evaluates.symm.trans (plain before).evaluates
      subst s'
      exact ⟨s,a,b,V,prefix,strict before,prime,above,fuel,resources,sub,factor,live,
        fun child => lost (target ▸ child)⟩
    · exact Or.inr (ih live)

theorem full_fuel_crossing (W : Position → Prop) (root : W start)
    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :
    ∃ ps : List ℕ, ps.length = 46 ∧ Within (EdgeLoss W) ps := by
  obtain ⟨s,ps,_,history,count,empty,_,_,_⟩ := nonterminal_at_zero
  exact ⟨ps,count,boundary_of_lost root history (zero s empty)⟩

#print axioms boundary_of_lost
#print axioms full_fuel_crossing
end MathFleet.W406.FullFuel

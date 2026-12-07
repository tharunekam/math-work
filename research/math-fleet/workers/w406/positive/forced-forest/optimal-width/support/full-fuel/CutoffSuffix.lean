import MathFleet.W406.TerminalPersistence
import MathFleet.W406.FullFuelBoundary

/-! A losing edge can be restricted to a chosen continuation of the original
registered history. This keeps all prices before the chosen state outside the
cutoff conclusion. The recurrence is TheBarLab's, with W43/W36's initial
states and W114's witness-family interpretation. -/
namespace MathFleet.W406.FullFuel
open Finset MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio

/-- A continuation from a state that was reached by an earlier run. -/
inductive Tail (base : Position) : Position → List Nat → Prop
  | nil : Tail base base []
  | step {s : Position} {qs : List Nat} {p k j : Nat} {U : Finset Nat}
      (past : Tail base s qs) (prime : p.Prime) (above : s.floor < p)
      (fuel : 0 < s.remaining) (available : j ≤ s.threes) (sub : U ⊆ s.support)
      (factor : 2^k * 3^j * (∏ r ∈ U, r) = p+1) :
      Tail base (next s p k j U) (p :: qs)

theorem Tail.asRun {base s : Position} {ps qs : List Nat} (tail : Tail base s qs)
    (initial : Run base ps) : Run s (qs ++ ps) := by
  induction tail with
  | nil => exact initial
  | step past prime above fuel available sub factor ih =>
    exact .step ih prime above fuel available sub factor

/-- The second argument of each edge test is its full predecessor word. -/
def WithinTail (base : List Nat) (test : Nat → List Nat → Prop) : List Nat → Prop
  | [] => False
  | p :: qs => test p (qs ++ base) ∨ WithinTail base test qs

/-- Split an existing run at a specified chronological prefix. The starting
state of the suffix is determined by the prefix word alone. -/
theorem split_run {ps qs : List Nat} {s : Position} (whole : Run s (qs ++ ps)) :
    Run (evaluate ps) ps ∧ Tail (evaluate ps) s qs := by
  induction qs generalizing s with
  | nil =>
    change Run s ps at whole
    rw [whole.evaluates]
    exact ⟨whole, .nil⟩
  | cons p qs ih =>
    change Run s (p :: (qs ++ ps)) at whole
    cases whole with
    | step past prime above fuel available sub factor =>
      obtain ⟨initial, suffix⟩ := ih past
      exact ⟨initial, .step suffix prime above fuel available sub factor⟩

theorem Tail.edge_loss {W : Position → Prop} {base s : Position} {ps qs : List Nat}
    (initial : Run base ps) (live : W base) (tail : Tail base s qs) :
    s.scale < twiceK s.threes s.support → ¬ W s → WithinTail ps (EdgeLoss W) qs := by
  classical
  induction tail with
  | nil =>
    intro _ lost
    exact (lost live).elim
  | @step s qs p k j U past prime above fuel available sub factor ih =>
    intro strict lost
    have parent : Run s (qs ++ ps) := past.asRun initial
    have child : Run (next s p k j U) (p :: (qs ++ ps)) :=
      .step parent prime above fuel available sub factor
    have earlier : s.scale < twiceK s.threes s.support :=
      lt_of_not_ge (fun h => (not_le_of_gt strict) (terminal_at_child parent child h))
    by_cases here : W s
    · exact Or.inl ⟨s,k,j,U,parent,earlier,prime,above,fuel,available,sub,factor,here,lost⟩
    · exact Or.inr (ih earlier here)

theorem mapWithinTail {base qs : List Nat} {A B : Nat → List Nat → Prop}
    : (∀ p ∈ qs, ∀ ps, A p ps → B p ps) →
      WithinTail base A qs → WithinTail base B qs := by
  induction qs with
  | nil =>
    intro _ witness
    exact False.elim witness
  | cons p qs ih =>
    intro convert witness
    rcases witness with here | later
    · exact Or.inl (convert p (List.mem_cons_self ..) _ here)
    · exact Or.inr (ih (fun q hq => convert q (List.mem_cons_of_mem _ hq)) later)

#print axioms split_run
#print axioms Tail.asRun
#print axioms Tail.edge_loss
#print axioms mapWithinTail
end MathFleet.W406.FullFuel

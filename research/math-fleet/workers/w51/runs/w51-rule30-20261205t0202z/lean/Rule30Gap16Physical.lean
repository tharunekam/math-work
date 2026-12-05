import FormalConjectures.Other.Rule30
import Rule30Gap16Result

/-! Physical specialization of the singleton horizon and lock time computed
in Proposition 1 of fractastical/morpholib. See also the conditional gate
analysis by G. P. J. W. Quint and Gemini, R30-20261109-a7e128. -/

namespace W51.Rule30Western16

/-- A physical western window can repeat after sixteen ticks exactly when
its largest diagonal coordinate is strictly less than 87,867. -/
theorem first_escape (r : Nat) :
    (∃ t : Nat, ∀ j≤r, Rule30.state t ((j:Int)-(t:Int)) =
      Rule30.state (t+16) ((j:Int)-((t+16:Nat):Int))) ↔ r<87867 :=
  W51.Gap16Result.first_escape Rule30.state (fun _ => rfl) (fun _ _ => rfl) r

/-- By tick 117,324 all lower coordinates repeat at sixteen ticks, diagonal
87,867 has complementary phases, and the full window repeats at 32 ticks. -/
theorem permanent_cycle (t : Nat) (late : 117324≤t) :
    (∀ (j : Nat), j≤87867 → (Rule30.state t ((j:Int)-(t:Int)) =
      Rule30.state (t+16) ((j:Int)-((t+16:Nat):Int)) ↔ j<87867)) ∧
    (∀ (j : Nat), j≤87867 → Rule30.state t ((j:Int)-(t:Int)) =
      Rule30.state (t+32) ((j:Int)-((t+32:Nat):Int))) :=
  W51.Gap16Result.permanent_cycle Rule30.state (fun _ => rfl) (fun _ _ => rfl) t late

#print axioms first_escape
#print axioms permanent_cycle
end W51.Rule30Western16

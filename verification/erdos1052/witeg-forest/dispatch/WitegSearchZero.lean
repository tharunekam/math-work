prelude
import WitegGenuineDispatch

namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch

def rootState : State := ⟨2048,[31,223,607],Fraction.one⟩


theorem valid_and_zero (w e : Nat) (mode : Mode) (closed : (searchMode w e mode).unresolved=0) :
    let c := makeConfig w e mode
    c.valid=true ∧ (visit c (e+2) rootState).unresolved=0 := by
  let c := makeConfig w e mode
  change c.valid=true ∧ (visit c (e+2) rootState).unresolved=0
  change (if c.valid then visit c (e+2) rootState else {unresolved:=1}).unresolved=0 at closed
  cases h : c.valid with
  | true =>
    rw [if_pos h] at closed
    exact ⟨rfl,closed⟩
  | false =>
    rw [if_neg (by rw [h]; decide)] at closed
    contradiction

#print axioms valid_and_zero
end WitegDispatchElimination

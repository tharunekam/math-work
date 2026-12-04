import Prefix258
import Objective48

namespace MO316208Prefix258.Integration

example (xs : List Nat) :
    MO316208Prefix258.adjSum xs = MO316208Lift.naturalSum xs := rfl

example (xs : List Nat) :
    MO316208Prefix258.adjSum xs = OMA.S_mo_316208.adjSum xs := rfl

example (n : Nat) :
    MO316208Lift.NaturalWitness n ↔
      ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ MO316208Prefix258.adjSum xs = 0 := Iff.rfl

theorem prefix_for_owner (n : Nat) (hn : 7<n) (hs : n<258) :
    MO316208Lift.NaturalWitness n := by
  exact MO316208Prefix258.finite_8_257 n hn (by omega)

theorem prefix_for_registered (n : Nat) (hn : 7<n) (hs : n<258) :
    ∃ xs : List Nat, xs.Perm (List.range' 1 n) ∧ OMA.S_mo_316208.adjSum xs = 0 :=
  prefix_for_owner n hn hs

#print axioms prefix_for_owner
#print axioms prefix_for_registered

end MO316208Prefix258.Integration

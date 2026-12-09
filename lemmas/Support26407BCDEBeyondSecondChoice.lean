prelude
import Support26407BCDEBeyondFloor
import Support26407BCDEBeyondSecondRowP
import Support26407BCDEBeyondSecondRowQ
import Support26407BCDEBeyondSecondRowR

namespace Support26407BCDEBeyondSecondChoice
open Support26407PredecessorForcing Support26407BCDEBeyondFloor

/-- With 92594535421 present, another outside prime lies in the displayed list. -/
theorem fromP {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) (hp : 92594535421 ∈ V) : ∃ q ∈ ([1804423130623, 4541118036991, 7540667007253, 7219829272063, 9728213485567] : List Nat), q ∈ V := by
  apply Classical.byContradiction
  intro absent
  apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyondSecondRowP.checked
    h.distinct (by decide +kernel) (add_known known hp) _ h.binaryFloor h.otherFloor h.ordinary h.child
    h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
  exact fun q hq hmember => absent ⟨q, hq, hmember⟩

/-- With 137437872127 present, another outside prime lies in the displayed list. -/
theorem fromQ {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) (hp : 137437872127 ∈ V) : ∃ q ∈ ([289075604863, 370378118731] : List Nat), q ∈ V := by
  apply Classical.byContradiction
  intro absent
  apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyondSecondRowQ.checked
    h.distinct (by decide +kernel) (add_known known hp) _ h.binaryFloor h.otherFloor h.ordinary h.child
    h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
  exact fun q hq hmember => absent ⟨q, hq, hmember⟩

/-- With 225618225631 present, another outside prime lies in the displayed list. -/
theorem fromR {V : List Nat} {u v seed : Nat} (h : Support V u v seed)
    (known : core ⊆ V) (hp : 225618225631 ∈ V) : ∃ q ∈ ([451236451261, 740756237461, 1481512583167] : List Nat), q ∈ V := by
  apply Classical.byContradiction
  intro absent
  apply Support26407PredecessorPhysical.contradict Support26407BCDEBeyondSecondRowR.checked
    h.distinct (by decide +kernel) (add_known known hp) _ h.binaryFloor h.otherFloor h.ordinary h.child
    h.unique h.seedExclusive h.binaryCongruence h.squareFree h.balance
  exact fun q hq hmember => absent ⟨q, hq, hmember⟩

#print axioms fromP
#print axioms fromQ
#print axioms fromR
end Support26407BCDEBeyondSecondChoice

import W51EvenWall60Exact
import W51EvenWall60Table

namespace W51.EvenWall60Result

open W51.EvenWall60Exact W51.EvenWall60Calibration W51.ForcedHalf

theorem physical_deadline {X} (e : Evolves (fun _ => false) X)
    (finite : ∀ j, 60≤j → X 0 j=false) : ∃ t, t≤114 ∧ t%2=0 ∧ X t 0=false :=
  W51.EvenWall60Bounds.deadline W51.EvenWall60Table.checked e finite

theorem extremal_rows {X} (e : Evolves (fun _ => false) X)
    (finite : ∀ j, 60≤j → X 0 j=false) :
    (∀ t, t<113 → t%2=0 → X t 0=true) ↔ ∃ a : Fin 4, ∀ j, X 0 j=(seed a.val).testBit j :=
  extremals W51.EvenWall60Table.checked e finite

theorem sharp_width60 :
    (∀ x : Nat, x<2^60 → ∃ t, t≤114 ∧ t%2=0 ∧ binary x t 0=false) ∧
    (∃ x : Nat, x<2^60 ∧ (∀ t, t<114 → t%2=0 → binary x t 0=true) ∧ binary x 114 0=false) :=
  sharp W51.EvenWall60Table.checked

#print axioms physical_deadline
#print axioms extremal_rows
#print axioms sharp_width60
end W51.EvenWall60Result

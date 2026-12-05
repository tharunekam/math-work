import Long69Cover
import BitSharp230T15
import BitSharp230T16

/-! The two 230-cell counterexamples carry both original progression properties. -/
namespace Green17Long69
open Green17Prefix204 Green17BitWitness

theorem witness230_at_three : ∃ f : Nat → Bool, Coloring 230 f ∧
    count (fun j => f (3+2*j)) 0 69=4 :=
  ⟨S230T15.f, ⟨free S230T15.red 230 S230T15.clean,
    hit S230T15.red S230T15.blue 230 S230T15.all_cells S230T15.blocked⟩, S230T15.four⟩

theorem witness230_at_one : ∃ f : Nat → Bool, Coloring 230 f ∧
    count (fun j => f (1+2*j)) 0 69=4 :=
  ⟨S230T16.f, ⟨free S230T16.red 230 S230T16.clean,
    hit S230T16.red S230T16.blue 230 S230T16.all_cells S230T16.blocked⟩, S230T16.four⟩

#print axioms witness230_at_three
#print axioms witness230_at_one
end Green17Long69

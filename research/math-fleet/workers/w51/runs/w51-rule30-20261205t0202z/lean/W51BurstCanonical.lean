import FormalConjectures.Other.Rule30
import W51BurstRotations

/-! Rotated three-black-phase exclusions at every onset for the canonical singleton center. -/

namespace W51.BurstGate

/-- Every rotation of the singleton center word with just three black
residues 0, 2, 3 is impossible for every period p ≥ 13 and every onset. -/
theorem canonical (N p rotation : Nat) (large : 13≤p) :
    ¬ (∀ t : Nat, Rule30.centerColumn (N+t)=decide ((t+rotation)%p=0 ∨
      (t+rotation)%p=2 ∨ (t+rotation)%p=3)) :=
  excludes_rotated_long Rule30.state (fun _ => rfl) (fun _ _ => rfl) p N rotation large

end W51.BurstGate

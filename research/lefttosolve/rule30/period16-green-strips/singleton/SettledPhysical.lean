prelude
import SeedFluxLeft

namespace Rule30SeedFlux

open Rule30LeftSeed
open Rule30Packed (read)

/-- The periodic sampling of a returned prefix equals the unbounded physical orbit. -/
theorem settled_physical_of_return (row : Nat)
    (reach : run 53562 1 71609 = row) (loop : run 53562 row 16 = row)
    (j n : Nat) (hj : j≤53562) :
    settled j (71609+n)=physical 1 (71609+n) ((j:Int)-1-((71609+n:Nat):Int)) := by
  let z : Int := (j:Int)-1
  have hz : z < (53562:Nat) := by dsimp [z]; omega
  have p : rel (71609+n)=n%16 := by unfold rel; omega
  have l : col j (n%16)=read (run 53562 row (n%16)) z :=
    bit_row 53562 1 71609 row (n%16) reach z hz
  have r : bit 1 (71609+n) z=read (run 53562 row n) z :=
    bit_row 53562 1 71609 row n reach z hz
  calc
    settled j (71609+n)=col j (n%16) := congrArg (col j) p
    _=read (run 53562 row (n%16)) z := l
    _=read (run 53562 row n) z :=
      congrArg (fun y => read y z) (from_return 53562 row 16 loop n)
    _=bit 1 (71609+n) z := r.symm
    _=physical 1 (71609+n) (z-((71609+n:Nat):Int)) := (physical_bit 1 (71609+n) z).symm

end Rule30SeedFlux
#print axioms Rule30SeedFlux.settled_physical_of_return

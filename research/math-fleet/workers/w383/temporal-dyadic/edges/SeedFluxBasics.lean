prelude
import LeftSeed

namespace Rule30SeedFlux
open Rule30LeftSeed
open Rule30Packed (read)

/-- The word is the exact moving-coordinate bit of the unbounded physical orbit. -/
def bit (seed age : Nat) (i : Int) := read (full seed age) i

theorem physical_bit (seed age : Nat) (i : Int) :
    physical seed age (i-(age:Int))=bit seed age i :=
  congrArg (read (full seed age)) (show i-(age:Int)+(age:Int)=i by omega)

theorem bit_row (w seed T row n : Nat) (reach : run w seed T=row) (i : Int) (hi : i<(w:Int)) :
    bit seed (T+n) i=read (run w row n) i := by
  calc
    _=read (run w seed (T+n)) i := (exact_prefix w seed (T+n) i hi).symm
    _=read (run w (run w seed T) n) i := congrArg (fun y => read y i) (run_add w seed T n)
    _=read (run w row n) i := congrArg (fun y => read (run w y n) i) reach

theorem bit_tick (seed age : Nat) (i : Int) :
    bit seed (age+1) i=(bit seed age (i-2) ^^ (bit seed age (i-1) || bit seed age i)) := by
  unfold bit
  rw [full,Rule30Packed.read_next]

end Rule30SeedFlux
#print axioms Rule30SeedFlux.physical_bit
#print axioms Rule30SeedFlux.bit_row
#print axioms Rule30SeedFlux.bit_tick

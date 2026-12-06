import FirstZeroRaw
namespace Green17FirstZero.External
open Std.Tactic.BVDecide.LRAT

def action24 (line : Nat × Nat) : IntAction :=
  let hints:=(digits 24 line.2).toArray
  if line.1=1 then .addEmpty 0 hints else .addRup 0 ((digits 12 line.1).map literal).toArray hints
def program (blocks : Array (Array (Nat × Nat))) : Array IntAction :=
  blocks.foldl (fun s b=>s ++ b.map action24) #[]

end Green17FirstZero.External

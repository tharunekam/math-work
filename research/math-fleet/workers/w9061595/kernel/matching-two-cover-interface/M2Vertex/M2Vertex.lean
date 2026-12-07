import M2Core

namespace E19MatchTwo

def marked (i : Nat) : Bool :=
  let (a,b,c) := rawDecode i
  (vmask i).testBit (a%11) && (vmask i).testBit (b%11) && (vmask i).testBit (c%11)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem all_marked : (List.range 165).all marked = true := by decide +kernel

theorem marked_at (i : Nat) (hi : i < 165) : marked i = true :=
  List.all_eq_true.mp all_marked i (List.mem_range.mpr hi)

end E19MatchTwo

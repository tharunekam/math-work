import SevenFiniteCore

namespace EricksonSevenFinite

/-- Combine the masks independently certified by a list of finite colorings. -/
def joinedMasks : List (Template × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 ||| joinedMasks ps

theorem certifyPieces (c : Nat) (pieces : List (Template × Nat)) :
    (pieces.all fun p => check p.1 c p.2) = true → Covered c (joinedMasks pieces) := by
  induction pieces with
  | nil =>
    intro _
    exact empty c
  | cons p ps ih =>
    intro valid
    simp only [List.all_cons, Bool.and_eq_true] at valid
    exact union (checked valid.1) (ih valid.2)

end EricksonSevenFinite

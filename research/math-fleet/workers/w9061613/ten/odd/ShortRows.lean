import ShallowDiagonal
namespace PentominoShallowDiagonal

def finiteFlags (i n : Nat) :=
  (fronts i (n-15)).all fun near => (PentominoOrdinaryFrontier.farCandidates 5 near).all fun far =>
    (List.range 4).all fun q => !(right q).contains far || (flag i (n%6)).testBit q

def shortRow (i : Nat) := (List.range 11).all (fun j=>finiteFlags i (30+j))

def shortPrefix : Nat → Bool
  | 0 => true
  | n+1 => shortPrefix n && shortRow n

theorem short_member {i limit : Nat} (yes : shortPrefix limit=true) (bound : i<limit) : shortRow i=true := by
  induction limit with
  | zero => omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp yes
    by_cases eq : i=n
    · simpa [eq] using both.2
    · exact ih both.1 (by omega)

end PentominoShallowDiagonal

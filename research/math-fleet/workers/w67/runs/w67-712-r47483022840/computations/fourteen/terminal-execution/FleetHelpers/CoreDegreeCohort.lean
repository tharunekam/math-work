import FleetHelpers.CoreDegreeFrontier

namespace FleetHelpers.CoreDegreeCohort

open FleetHelpers.LinkCertificate FleetHelpers.CoreDegreeFrontier

/-- A single canonical deletion mask excludes every legal link of the prescribed size
whose vertex degrees meet the necessary conditions for a maximizing deletion. -/
def Blocked (n want base : Nat) : Prop :=
  ∀ m : Nat, (present (pairs n).length m).length = want →
    Legal n base m → MeetsMinimum n base want m → False

def AllBlocked (n want : Nat) (bases : List Nat) : Prop :=
  ∀ b ∈ bases, Blocked n want b

theorem no_rows (n want : Nat) : AllBlocked n want [] := by
  intro b h
  exact False.elim (List.not_mem_nil h)

theorem add_row {n want b : Nat} {bs : List Nat}
    (row : Blocked n want b) (tail : AllBlocked n want bs) :
    AllBlocked n want (b :: bs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | h
  · exact row
  · exact tail _ h

theorem append_rows {n want : Nat} {xs ys : List Nat}
    (left : AllBlocked n want xs) (right : AllBlocked n want ys) :
    AllBlocked n want (xs ++ ys) := by
  intro b hb
  rcases List.mem_append.mp hb with h | h
  · exact left b h
  · exact right b h

end FleetHelpers.CoreDegreeCohort

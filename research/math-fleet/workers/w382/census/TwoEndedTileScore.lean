import AvailabilityPrefix

namespace FourTermInterval.AvailabilityCatalogue

/-- Split a residual interval into at most three pieces of width at most twenty.
Starting the long piece at either end often gives a different bound. -/
def tiles20 (right : Bool) (n : Nat) : List Nat :=
  if right then [n-40, min 20 (n-20), min 20 n]
  else [min 20 n, min 20 (n-20), n-40]

theorem tiles20_sum (right : Bool) (n : Nat) : (tiles20 right n).sum = n := by
  cases right <;> simp [tiles20] <;> omega

theorem tiles20_width (right : Bool) (n : Nat) (fits : n ≤ 45) (k : Nat) (member : k ∈ tiles20 right n) :
    k ≤ 20 := by
  cases right <;> simp [tiles20] at member <;> omega

def tileScore (cap : Nat → Nat) (right : Bool) (j n banned : Nat) : Nat :=
  GroupedMask.cost cap (available 45 banned) j (tiles20 right n)

theorem tileScore_valid {cap : Nat → Nat} (oracle : GroupedMask.Oracle 20 cap) (right : Bool) :
    ValidScore 45 (tileScore cap right) :=
  masked_valid oracle (tiles20 right) (fun n _ => tiles20_sum right n)
    (fun n fits k member => tiles20_width right n fits k member)

end FourTermInterval.AvailabilityCatalogue

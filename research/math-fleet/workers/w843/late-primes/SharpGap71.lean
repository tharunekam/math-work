prelude
import Init.Data.List.Nat.Range
import Init.Omega

namespace Fleet687.SharpGap71

def rows : List (Nat × Nat) := [(2, 0), (3, 0), (5, 2), (7, 5), (11, 7), (13, 10), (17, 14), (19, 14), (23, 13), (29, 26), (31, 22), (37, 11), (41, 2), (43, 35), (47, 25), (53, 26), (59, 32), (61, 41), (67, 16)]

def hit (n : Nat) : Bool := rows.any fun r => n % r.1 == r.2
def sites : List Nat := (List.range 143).map (· + 1)

/-- Every interior site is removed by an explicitly specified old prime.
The two endpoints survive. -/
theorem two_old_survivors : sites.filter (fun n => !hit n) = [1,143] := by
  decide +kernel

/-- Choosing 1 modulo the new prime 71 removes both old survivors at once. -/
theorem all_after_71 : sites.all (fun n => hit n || n % 71 == 1) = true := by
  decide +kernel

#print axioms two_old_survivors
#print axioms all_after_71

end Fleet687.SharpGap71

prelude
import Init.Omega
import Init.Data.List.Basic

namespace FleetHelpers.SeventeenHoleCount

/-- A signed deletion cap and the 333-edge 90-arc exclusion bound the number of incident holes. -/
theorem vertex (b g h : Nat) (degree : g + h + 15 = 5 * b)
    (signed : h ≤ 3 + g) (excluded : ¬(b = 4 ∧ g = 1)) : h + 9 ≤ 3 * b := by
  by_cases small : b ≤ 3
  · omega
  by_cases four : b = 4
  · omega
  by_cases five : b = 5
  · omega
  omega

def blankSum : List (Nat × Nat) → Nat
  | [] => 0
  | (b, _) :: xs => b + blankSum xs

def holeSum : List (Nat × Nat) → Nat
  | [] => 0
  | (_, h) :: xs => h + holeSum xs

theorem sum_bound (xs : List (Nat × Nat)) (bound : ∀ (x : Nat × Nat), List.Mem x xs → x.2 + 9 ≤ 3 * x.1) :
    holeSum xs + 9 * xs.length ≤ 3 * blankSum xs := by
  induction xs with
  | nil => decide
  | cons x tail ih =>
    have first := bound x (List.Mem.head tail)
    have rest := ih (fun y hy => bound y (List.Mem.tail x hy))
    cases x with
    | mk b h =>
      change h + holeSum tail + 9 * (tail.length + 1) ≤ 3 * (b + blankSum tail)
      change h + 9 ≤ 3 * b at first
      omega

/-- Seventeen marked vertices cannot have the forced blank and hole totals. -/
theorem impossible (xs : List (Nat × Nat)) (n : xs.length = 17)
    (blank : blankSum xs = 68) (holes : holeSum xs = 63)
    (local_bound : ∀ (x : Nat × Nat), List.Mem x xs → ∃ g, g + x.2 + 15 = 5 * x.1 ∧
      x.2 ≤ 3 + g ∧ ¬(x.1 = 4 ∧ g = 1)) : False := by
  have each : ∀ (x : Nat × Nat), List.Mem x xs → x.2 + 9 ≤ 3 * x.1 := by
    intro x hx
    obtain ⟨g, d, s, e⟩ := local_bound x hx
    exact vertex x.1 g x.2 d s e
  have total := sum_bound xs each
  omega

end FleetHelpers.SeventeenHoleCount

#print axioms FleetHelpers.SeventeenHoleCount.impossible

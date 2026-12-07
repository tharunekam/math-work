prelude
import Init.Omega

namespace FleetHelpers.TwelveRowPrices

structure Target where
  row : Nat
  fromTwo : Nat
  fromFour : Nat
  fromFive : Nat
  isolated : Nat

def two (v : Target) : Nat := if v.row = 2 then 1 else 0
def five (v : Target) : Nat := if v.row = 5 then 1 else 0

def Valid (v : Target) : Prop :=
  v.isolated ≤ 1 ∧ v.fromFour ≤ 3 ∧ 4 ≤ v.fromTwo + v.fromFour + v.fromFive ∧
  (v.row = 2 → v.fromTwo + 3 * v.fromFour + 4 * v.fromFive = 21 + 2 * v.isolated) ∧
  (v.row = 5 → v.fromTwo + 3 * v.fromFour + 4 * v.fromFive = 12 + 2 * v.isolated)

/-- A degree-two target costs three units and a degree-five target costs four.
The budget counts each arc from a two-row three times, every arc from a
four-row once, and each isolated vertex twice. -/
theorem localPrice (v : Target) (h : Valid v) :
    3 * two v + 4 * five v ≤ 3 * v.fromTwo + v.fromFour + 2 * v.isolated := by
  obtain ⟨hi, hq, hpred, ht, hp⟩ := h
  have casesQ : v.fromFour = 0 ∨ v.fromFour = 1 ∨ v.fromFour = 2 ∨ v.fromFour = 3 := by
    omega
  by_cases htwo : v.row = 2
  · have hfive : v.row ≠ 5 := by omega
    have eqn := ht htwo
    simp only [two, five, if_pos htwo, if_neg hfive]
    rcases casesQ with h0 | h1 | h2 | h3 <;> omega
  · by_cases hfive : v.row = 5
    · have eqn := hp hfive
      simp only [two, five, if_neg htwo, if_pos hfive]
      rcases casesQ with h0 | h1 | h2 | h3 <;> omega
    · simp [two, five, htwo, hfive]

def total (f : Target → Nat) : List Target → Nat
  | [] => 0
  | x :: xs => f x + total f xs

theorem totalPrice (xs : List Target) (h : ∀ v ∈ xs, Valid v) :
    3 * total two xs + 4 * total five xs ≤
      3 * total Target.fromTwo xs + total Target.fromFour xs + 2 * total Target.isolated xs := by
  induction xs with
  | nil => simp [total]
  | cons v xs ih =>
    have hv := localPrice v (h v (by simp))
    have hs := ih (fun w hw => h w (by simp [hw]))
    simp only [total]
    omega

/-- The B histogram needs at least 34 units. Its two two-rows, three
four-rows and three isolated vertices supply only 30. -/
theorem noHistogramB (xs : List Target) (h : ∀ v ∈ xs, Valid v)
    (twoCount : total two xs = 2) (fiveCount : total five xs = 7)
    (twoArcs : total Target.fromTwo xs = 4) (fourArcs : total Target.fromFour xs = 12)
    (isolates : total Target.isolated xs = 3) : False := by
  have bound := totalPrice xs h
  omega

#print axioms localPrice
#print axioms totalPrice
#print axioms noHistogramB

end FleetHelpers.TwelveRowPrices

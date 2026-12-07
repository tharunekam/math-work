module
prelude
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.FixedTotalCarries

/-- Number of first-input digits that send incoming c to outgoing zero
when the sum digit z is prescribed. Incoming carry c is 0 or 1. -/
def low (z c : Nat) := z+1-c

theorem digit_no_carry {b z c x : Nat} (bz : z<b) (hc : c≤1) :
    (∃ y, y<b ∧ x+y+c=z) ↔ x<low z c := by
  unfold low
  constructor
  · rintro ⟨y, _, eq⟩
    omega
  · intro lt
    exact ⟨z-x-c, by omega, by omega⟩

theorem digit_carry {b z c x : Nat} (hc : c≤1) (hx : x<b) :
    (∃ y, y<b ∧ x+y+c=z+b) ↔ low z c≤x := by
  unfold low
  constructor
  · rintro ⟨y, hy, eq⟩
    omega
  · intro le
    exact ⟨z+b-x-c, by omega, by omega⟩

/-- Reflecting the output digit and both carry bits preserves the
transition multiplicity. Thus the distribution of the information term
under a uniform output digit and first input is independent of c. -/
def mass (b z c e : Nat) : Nat :=
  if e=0 then low z c else b-low z c

theorem reflected_mass {b z c e : Nat} (hz : z<b) (hc : c≤1) (he : e≤1) :
    mass b (b-1-z) (1-c) (1-e) = mass b z c e := by
  unfold mass low
  split <;> split <;> omega

/-- In a column of a given carry word, reflect all three role digits
if it carries out. Their transformed sum drops by one exactly on switches. -/
def turn (c e : Nat) := if c=e then 0 else 1

theorem column_budget {b z x y c e : Nat}
    (hz : z<b) (hx : x<b) (hy : y<b) (hc : c≤1) (he : e≤1)
    (eq : x+y+c=z+b*e) :
    (if e=0 then x+y+(b-1-z) else (b-1-x)+(b-1-y)+z) =
      b-1-turn c e := by
  have ce : e=0 ∨ e=1 := by omega
  have cc : c=0 ∨ c=1 := by omega
  rcases ce with rfl|rfl <;> rcases cc with rfl|rfl <;>
    dsimp [turn] <;> simp at eq <;> omega

end Erdos41.FixedTotalCarries

module
prelude
public import Init.Omega
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Lemmas

@[expose] public section

namespace Erdos28.FiniteEnergy

/-- The loss from the parity-corrected linear upper bound at counts at most seven. -/
def defect : Nat → Nat
  | 1 => 12
  | 2 => 8
  | 3 => 16
  | 4 => 8
  | 5 => 12
  | _ => 0

def oneMark (r : Nat) : Nat := if r = 1 then 1 else 0

def total (f : Nat → Nat) (xs : List Nat) : Nat := (xs.map f).sum

/-- Exact loss and the part forced by a representation count of one. -/
theorem scalar {r : Nat} (cap : r ≤ 7) :
    r*r + defect r = 6*r + 7*(r%2) ∧ 12*oneMark r ≤ defect r := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst r <;> decide

theorem scalar_upper {r : Nat} (cap : r ≤ 7) : r*r ≤ 6*r + 7*(r%2) := by
  have h := (scalar cap).1
  omega

/-- Exact energy and aggregate loss for any finite list of capped counts. -/
theorem summed (xs : List Nat) :
    (∀ r, r ∈ xs → r ≤ 7) →
    total (fun r => r*r) xs + total defect xs =
        6*total id xs + 7*total (fun r => r%2) xs ∧
    12*total oneMark xs ≤ total defect xs := by
  induction xs with
  | nil => intro _; decide
  | cons a as ih =>
    intro cap
    have headCap : a ≤ 7 := cap a (by simp)
    have tailCap : ∀ r, r ∈ as → r ≤ 7 := fun r hr => cap r (List.mem_cons_of_mem a hr)
    obtain ⟨he,hle⟩ := scalar headCap
    obtain ⟨te,tle⟩ := ih tailCap
    simp only [total, List.map_cons, List.sum_cons, id_eq] at te tle ⊢
    constructor <;> omega

/-- Two separate count-one positions, including any initial, middle and final
segments, suffice for the improvement by 24. -/
theorem two_marks (left middle right : List Nat) :
    2 ≤ total oneMark (left ++ (1 :: (middle ++ (1 :: right)))) := by
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have h : oneMark 1 = 1 := rfl
  rw [h]
  omega

theorem energy_upper {counts : List Nat} {k : Nat}
    (cap : ∀ r, r ∈ counts → r ≤ 7)
    (pairs : total id counts = k^2)
    (diagonals : total (fun r => r%2) counts = k)
    (two : 2 ≤ total oneMark counts) :
    total (fun r => r*r) counts ≤ 6*k^2 + 7*k - 24 := by
  obtain ⟨e,loss⟩ := summed counts cap
  rw [pairs,diagonals] at e
  omega

/-- The two occurrences are witnessed by their locations in the count list. -/
theorem energy_upper_at_two_positions {counts : List Nat} {k : Nat}
    (cap : ∀ r, r ∈ counts → r ≤ 7)
    (pairs : total id counts = k^2)
    (diagonals : total (fun r => r%2) counts = k)
    (left middle right : List Nat)
    (positions : counts = left ++ (1 :: (middle ++ (1 :: right)))) :
    total (fun r => r*r) counts ≤ 6*k^2 + 7*k - 24 := by
  apply energy_upper cap pairs diagonals
  rw [positions]
  exact two_marks left middle right

#print axioms scalar
#print axioms summed
#print axioms energy_upper_at_two_positions

end Erdos28.FiniteEnergy

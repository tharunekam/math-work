module

public import Init

@[expose] public section
namespace Erdos41.ProjectiveRadix

/-- The count marker and radix for an h-term mixed sum. -/
def tag (h q m : Nat) : Nat := q * (h - 1) + h * m + 1

def radix (h q m : Nat) : Nat := tag h q m * (h - 1) + q * h + h * m + 1

private theorem no_intermediate_cell {b i j x y : Nat}
    (lo : y < x) (hi : x < y + b) (eqn : b * i + x = b * j + y) : False := by
  by_cases le : j ≤ i
  · have step := Nat.mul_le_mul_left b le
    omega
  · have step := Nat.mul_le_mul_left b (show i + 1 ≤ j by omega)
    rw [Nat.mul_succ] at step
    omega

private theorem count_le {h q m r s i j u v : Nat}
    (left : r ≤ h) (right : s ≤ h)
    (lu : u ≤ q * r + h * m) (rv : v ≤ q * s + h * m)
    (empty : s = 0 → j = 0)
    (eqn : radix h q m * i + (tag h q m * r + u) =
      radix h q m * j + (tag h q m * s + v)) : r ≤ s := by
  by_cases le : r ≤ s
  · exact le
  have succle : s + 1 ≤ r := by omega
  have tg : tag h q m = q * (h - 1) + h * m + 1 := rfl
  have base : radix h q m = tag h q m * (h - 1) + q * h + h * m + 1 := rfl
  by_cases zero : s = 0
  · have hj := empty zero
    subst s
    subst j
    simp only [Nat.mul_zero, Nat.zero_add] at eqn rv
    have tpos := Nat.mul_le_mul_left (tag h q m) (show 1 ≤ r by omega)
    rw [Nat.mul_one] at tpos
    omega
  · have boundS := Nat.mul_le_mul_left q (show s ≤ h - 1 by omega)
    have boundR := Nat.mul_le_mul_left q left
    have step := Nat.mul_le_mul_left (tag h q m) succle
    rw [Nat.mul_succ] at step
    have steps := Nat.mul_le_mul_left (tag h q m) (show r ≤ s + (h - 1) by omega)
    rw [Nat.mul_add] at steps
    exact False.elim (no_intermediate_cell (by omega) (by omega) eqn)

/-- Equal encoded h-sums have equal fresh counts, equal high-coordinate sums
and equal residual sums. The residual includes the old entries. -/
theorem separate {h q m r s i j u v : Nat}
    (left : r ≤ h) (right : s ≤ h)
    (lu : u ≤ q * r + h * m) (rv : v ≤ q * s + h * m)
    (empty₁ : r = 0 → i = 0) (empty₂ : s = 0 → j = 0)
    (eqn : radix h q m * i + (tag h q m * r + u) =
      radix h q m * j + (tag h q m * s + v)) : r = s ∧ i = j ∧ u = v := by
  have rs := count_le left right lu rv empty₂ eqn
  have sr := count_le right left rv lu empty₁ eqn.symm
  have same : r = s := by omega
  subst s
  have bound := Nat.mul_le_mul_left q left
  have base : radix h q m = tag h q m * (h - 1) + q * h + h * m + 1 := rfl
  have small₁ : u < radix h q m := by omega
  have small₂ : v < radix h q m := by omega
  have rem : u + radix h q m * i = v + radix h q m * j := by omega
  have e := congrArg (fun n => n % radix h q m) rem
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small₁, Nat.mod_eq_of_lt small₂] at e
  exact ⟨rfl, Nat.mul_left_cancel (by omega : 0 < radix h q m) (by omega), e⟩

#print axioms separate
end Erdos41.ProjectiveRadix

import Mathlib

namespace Erdos132.TernaryNeighborhood

def cap (i : ℕ) : ℕ := if i / 3 = i % 3 then 4 else 3

def joins (axes : Bool) (i j : ℕ) : Bool :=
  (i != j) && (((i / 3 == j / 3) || (i % 3 == j % 3)) == axes)

def incidentCapacity (axes : Bool) (i : ℕ) : ℕ :=
  ((List.range 9).map fun j => if joins axes i j then cap j else 0).sum

theorem neighborhood_bound : ∀ (axes : Bool) (i : Fin 9),
    incidentCapacity axes i.val ≤ 14 := by decide

theorem two_banks {n k₀ k₁ e₀ e₁ : ℕ} (hn : 0 < n)
    (h₀ : k₀ * n < e₀) (h₁ : k₁ * n < e₁)
    (b₀ : e₀ ≤ 7 * n) (b₁ : e₁ ≤ 7 * n) : k₀ + k₁ ≤ 12 := by
  have c₀ : k₀ < 7 := by
    by_contra! h
    have bad := Nat.mul_le_mul_right n h
    omega
  have c₁ : k₁ < 7 := by
    by_contra! h
    have bad := Nat.mul_le_mul_right n h
    omega
  omega

#print axioms neighborhood_bound
#print axioms two_banks

end Erdos132.TernaryNeighborhood

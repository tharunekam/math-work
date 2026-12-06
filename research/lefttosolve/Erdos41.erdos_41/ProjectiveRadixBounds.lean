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

/-- Twice the widths of the two sides must fit between a center residue and
each of the adjacent multiples of the radix. -/
def clears (base center totalWidth : Nat) : Prop :=
  totalWidth ≤ 2 * center ∧ totalWidth ≤ 2 * (base - center)

private theorem add_residue {base a b : Nat} (ha : a < base) (hb : b < base) :
    (a + b) % base = a + b ∨ (a + b) % base + base = a + b := by
  by_cases inside : a + b < base
  · exact Or.inl (Nat.mod_eq_of_lt inside)
  · right
    have ge : base ≤ a + b := by omega
    have small : a + b - base < base := by omega
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt small]
    omega

/-- The three pairwise circle distances in a chain bound the total width
of its five high vertices and both padding anchors. -/
theorem band_chain {base a b x y z u v anchor₁ anchor₂ : Nat}
    (ha : a < base) (hb : b < base)
    (first : clears base a (x + y + u + 2 * anchor₁))
    (second : clears base b (u + z + v + 2 * anchor₂))
    (endpoints : clears base ((a + b) % base) (x + y + z + v)) :
    x + y + z + u + v + anchor₁ + anchor₂ ≤ base := by
  obtain ⟨a₁,a₂⟩ := first
  obtain ⟨b₁,b₂⟩ := second
  obtain ⟨c₁,c₂⟩ := endpoints
  have hc : (a + b) % base < base := Nat.mod_lt _ (by omega)
  rcases add_residue ha hb with h | h <;> omega

/-- Arbitrary center tags in a full-width mixed cubic chain force radix
at least seven times the common digit width. -/
theorem seven_necessary {base a b w : Nat} (ha : a < base) (hb : b < base)
    (first : clears base a (5 * w)) (second : clears base b (5 * w))
    (endpoints : clears base ((a + b) % base) (4 * w)) : 7 * w ≤ base := by
  have f : clears base a (w + w + w + 2 * w) := by
    have eqn : w + w + w + 2 * w = 5 * w := by omega
    rw [eqn]
    exact first
  have s : clears base b (w + w + w + 2 * w) := by
    have eqn : w + w + w + 2 * w = 5 * w := by omega
    rw [eqn]
    exact second
  have e : clears base ((a + b) % base) (w + w + w + w) := by
    have eqn : w + w + w + w = 4 * w := by omega
    rw [eqn]
    exact endpoints
  have result := band_chain ha hb f s e
  omega

#print axioms band_chain
#print axioms seven_necessary
end Erdos41.ProjectiveRadix

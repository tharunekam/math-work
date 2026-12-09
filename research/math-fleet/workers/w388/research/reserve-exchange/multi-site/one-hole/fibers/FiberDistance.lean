prelude
import Init.Omega
import Init.Classical

namespace W388FiberDistance

/-- Two assignments change at most one coordinate. -/
def Close {ι α : Type} (x y : ι → α) : Prop :=
  ∀ i j, x i ≠ y i → x j ≠ y j → i = j

theorem common_coordinate {ι α : Type} {good : (ι → α) → Prop}
    (near : ∀ x y, good x → good y → Close x y)
    {x y : ι → α} (hx : good x) (hy : good y) {i : ι} (diff : x i ≠ y i)
    {z : ι → α} (hz : good z) {j : ι} (off : j ≠ i) : z j = x j := by
  cases Classical.em (z j = x j) with
  | inl equal => exact equal
  | inr zx =>
    have yi : x j = y j := by
      cases Classical.em (x j = y j) with
      | inl yes => exact yes
      | inr no => exact False.elim (off (near x y hx hy j i no diff))
    have zi : z i = x i := by
      cases Classical.em (z i = x i) with
      | inl yes => exact yes
      | inr no => exact False.elim (off (near z x hz hx j i zx no))
    have zyi : z i ≠ y i := fun eq => diff (zi.symm.trans eq)
    have zyj : z j ≠ y j := fun eq => zx (eq.trans yi.symm)
    exact False.elim (off (near z y hz hy j i zyj zyi))

theorem two_fixed_slots {ι α : Type} {good : (ι → α) → Prop}
    (near : ∀ x y, good x → good y → Close x y)
    {x y : ι → α} (hx : good x) (hy : good y) {i : ι} (diff : x i ≠ y i)
    (slots : ∀ z, good z → z i = x i ∨ z i = y i)
    {z : ι → α} (hz : good z) : z = x ∨ z = y := by
  cases slots z hz with
  | inl atX =>
    apply Or.inl
    apply funext
    intro j
    cases Classical.em (j = i) with
    | inl same => exact same.symm ▸ atX
    | inr off => exact common_coordinate near hx hy diff hz off
  | inr atY =>
    apply Or.inr
    apply funext
    intro j
    cases Classical.em (j = i) with
    | inl same => exact same.symm ▸ atY
    | inr off => exact (common_coordinate near hx hy diff hz off).trans
        (common_coordinate near hx hy diff hy off).symm

theorem changed_rows_dominate (h m : Nat) (many : 2 ≤ h)
    (capacity : m * (h - 1) ≤ h * (h - 1)) : m ≤ h := by
  cases Classical.em (m ≤ h) with
  | inl yes => exact yes
  | inr no =>
    have lt : h < m := by omega
    have positive : 0 < h - 1 := by omega
    exact False.elim ((Nat.not_lt_of_ge capacity) (Nat.mul_lt_mul_of_pos_right lt positive))

theorem hybrid_budget (s left right common either : Nat)
    (left_size : left ≤ 2*s) (right_size : right ≤ 2*s)
    (hybrid : s ≤ common) (identity : either+common = left+right) : either ≤ 3*s := by
  omega

theorem near_at_fixed_defect (k s h m c : Nat) (rows : k = h + m + c)
    (range : 6*s + 3 ≤ k) (changes : h + c ≤ 3*s + 1)
    (capacity : m*(h-1) ≤ h*(h-1)) : h ≤ 1 := by
  cases Classical.em (h ≤ 1) with
  | inl few => exact few
  | inr many =>
    have bound := changed_rows_dominate h m (by omega) capacity
    omega

#print axioms common_coordinate
#print axioms two_fixed_slots
#print axioms changed_rows_dominate
#print axioms hybrid_budget
#print axioms near_at_fixed_defect

end W388FiberDistance

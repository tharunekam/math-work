import SplitForestCancellation

/-!
# Integer Euler-product expansions for the supplier mass bridge

Session: sess-20261211-2258-08fc.

These finite identities use the unchanged `eulerNum` from the split-forest
development. They formalize the product-expansion and telescoping steps in
W154's `DYADIC-SUBTREE-TAIL.md`; they do not assume a new forest structure or
claim the existence of a free prime-power component.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SupplierDyadic08fc

open Erdos1052.SplitForestDyadic

/-- The sum of the products obtained by omitting one list entry, with each
position counted once. This definition also covers zero entries and repeats. -/
def linear : List Nat → Nat
  | [] => 0
  | v :: xs => xs.prod + v * linear xs

/-- The exact one-step Euler excess, in natural arithmetic. -/
theorem euler_gap_cons (v : Nat) (xs : List Nat) :
    eulerNum (v :: xs) - (v :: xs).prod =
      xs.prod + (v + 1) * (eulerNum xs - xs.prod) := by
  have monotone := Nat.mul_le_mul_left (v + 1) (eulerLower xs)
  change (v + 1) * eulerNum xs - v * xs.prod = _
  rw [Nat.mul_sub]
  simp only [Nat.add_mul, Nat.one_mul] at monotone ⊢
  omega

/-- The linear terms in the product expansion are bounded by its full excess. -/
theorem linear_le_gap (xs : List Nat) :
    linear xs ≤ eulerNum xs - xs.prod := by
  induction xs with
  | nil => simp [linear, eulerNum]
  | cons v xs ih =>
      rw [linear, euler_gap_cons]
      exact Nat.add_le_add_left
        (Nat.le_trans (Nat.mul_le_mul_left v ih)
          (Nat.mul_le_mul_right _ (Nat.le_succ v))) _

/-- Clearing the product denominator of a sum of bounded reciprocal weights.
No positivity or distinctness of list entries is required. -/
theorem weighted_prod_le_linear (xs : List Nat) (w : Nat → Nat) (D : Nat)
    (bounded : ∀ v ∈ xs, w v * v ≤ D) :
    (xs.map w).sum * xs.prod ≤ D * linear xs := by
  induction xs with
  | nil => simp [linear]
  | cons v xs ih =>
      have head := bounded v (by simp)
      have tail := ih (fun u hu => bounded u (by simp [hu]))
      change (w v + (xs.map w).sum) * (v * xs.prod) ≤
        D * (xs.prod + v * linear xs)
      calc
        _ = (w v * v) * xs.prod + v * ((xs.map w).sum * xs.prod) := by
          rw [Nat.add_mul]
          ac_rfl
        _ ≤ D * xs.prod + v * (D * linear xs) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ head) (Nat.mul_le_mul_left v tail)
        _ = _ := by
          rw [Nat.mul_add]
          ac_rfl

/-- The same weighted sum is bounded by the actual Euler-product excess. -/
theorem weighted_prod_le_gap (xs : List Nat) (w : Nat → Nat) (D : Nat)
    (bounded : ∀ v ∈ xs, w v * v ≤ D) :
    (xs.map w).sum * xs.prod ≤ D * (eulerNum xs - xs.prod) :=
  Nat.le_trans (weighted_prod_le_linear xs w D bounded)
    (Nat.mul_le_mul_left D (linear_le_gap xs))

/-- The exact local condition needed at every suffix in the telescoping
expansion. The actual forest application must prove these conditions. -/
def TailBound (D : Nat) (w : Nat → Nat) : List Nat → Prop
  | [] => True
  | v :: xs => D * xs.prod ≤ w v * (v + 1) * eulerNum xs ∧ TailBound D w xs

/-- Suffix bounds give the opposite product-cleared inequality for the
actual Euler excess. Empty lists and zero weights retain their exact meaning. -/
theorem gap_le_weighted_euler (xs : List Nat) (w : Nat → Nat) (D : Nat)
    (bounded : TailBound D w xs) :
    D * (eulerNum xs - xs.prod) ≤ eulerNum xs * (xs.map w).sum := by
  induction xs with
  | nil => simp [eulerNum]
  | cons v xs ih =>
      have head := bounded.1
      have tail := ih bounded.2
      rw [euler_gap_cons]
      change D * (xs.prod + (v + 1) * (eulerNum xs - xs.prod)) ≤
        ((v + 1) * eulerNum xs) * (w v + (xs.map w).sum)
      calc
        _ = D * xs.prod + (v + 1) * (D * (eulerNum xs - xs.prod)) := by
          rw [Nat.mul_add]
          ac_rfl
        _ ≤ w v * (v + 1) * eulerNum xs +
            (v + 1) * (eulerNum xs * (xs.map w).sum) :=
          Nat.add_le_add head (Nat.mul_le_mul_left (v + 1) tail)
        _ = _ := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
          ac_rfl

end SupplierDyadic08fc

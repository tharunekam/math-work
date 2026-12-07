prelude
import Init.Data.Nat.Basic

namespace A087597.EvenGap

/-- Twice the left endpoint when the power-of-ten multiplier is (2r)^2. -/
def base (n r : Nat) : Nat := (r+r)*(r+r)*(n*(n+1))
def admits (n r : Nat) : Prop := Exists (fun m : Nat =>
  base n r ≤ m*(m+1) ∧ m*(m+1) < base n r + 8*(r*r))

private theorem centered (n r : Nat) :
    (r*(n+n+1))*(r*(n+n+1)) = base n r + r*r := by
  simp only [base, Nat.mul_add, Nat.mul_one,
    Nat.mul_comm, Nat.mul_left_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem capacity (r : Nat) : r*(r+7*r) = 8*(r*r) := by
  rw [Nat.mul_add, Nat.mul_left_comm r 7]
  exact Eq.trans (Nat.add_comm _ _) (Eq.symm (Nat.succ_mul 7 (r*r)))

private theorem product_mono {x y : Nat} (h : x ≤ y) :
    x*(x+1) ≤ y*(y+1) := Nat.mul_le_mul h (Nat.add_le_add_right h 1)

/-- Exact criterion for an extension of any even decimal width, using
r = 10^s/2. All the variables range over natural numbers. -/
theorem exact_gap (n r : Nat) (hr : 0<r) : admits n r ↔ n+n+1 < 7*r := by
  let s := n+n+1
  let mid := r*s
  have square : mid*mid = base n r+r*r := centered n r
  have upper : mid*(mid+1) = base n r + r*(r+s) := by
    rw [Nat.mul_succ, square, Nat.add_assoc, Nat.mul_add]
  constructor
  case mp =>
    intro sol
    cases sol with
    | intro m hm =>
      cases Nat.lt_or_ge s (7*r) with
      | inl yes => exact yes
      | inr no =>
        have seven : r < 7*r := by
          have hh := Nat.mul_lt_mul_of_pos_right (show 1<7 by decide) hr
          rw [Nat.one_mul] at hh
          exact hh
        have grid : r*r < mid := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le seven no) hr
        have size := Nat.mul_le_mul_left r (Nat.add_le_add_left no r)
        rw [capacity] at size
        cases Nat.lt_or_ge m mid with
        | inl below =>
          have ma : m+1 ≤ mid := below
          have f := Nat.mul_le_mul_left m ma
          have g := Nat.add_le_add_right (Nat.le_trans hm.1 f) mid
          have limit : (m+1)*mid ≤ mid*mid := Nat.mul_le_mul_right mid ma
          rw [Nat.succ_mul] at limit
          have combined := Nat.le_trans g limit
          rw [square] at combined
          have opposite : mid ≤ r*r := Nat.le_of_add_le_add_left combined
          exact False.elim ((Nat.not_lt_of_ge opposite) grid)
        | inr above =>
          have limit := product_mono above
          rw [upper] at limit
          have blocked := Nat.le_trans (Nat.add_le_add_left size (base n r)) limit
          exact False.elim ((Nat.not_lt_of_ge blocked) hm.2)
  case mpr =>
    intro yes
    have room := Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left yes r) hr
    rw [capacity] at room
    have low : base n r ≤ mid*(mid+1) := by
      rw [upper]
      exact Nat.le_add_right _ _
    have high : mid*(mid+1) < base n r + 8*(r*r) := by
      rw [upper]
      exact Nat.add_lt_add_left room _
    exact ⟨mid, low, high⟩

#print axioms exact_gap
end A087597.EvenGap


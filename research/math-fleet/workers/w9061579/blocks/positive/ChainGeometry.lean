prelude
import Init.Data.Nat.Basic
import Init.Data.Nat.Div.Basic
import BareConsecutive
import NatGap

namespace A087597.ChainGeometry
open A087597.BarePrefix

theorem product_eq_double_triangle (n : Nat) : n*(n+1) = 2 * triangle n := by
  have even : Exists (fun k : Nat => n*(n+1) = 2*k) := by
    induction n with
    | zero => exact ⟨0, rfl⟩
    | succ n ih =>
      cases ih with
      | intro k hk =>
        refine ⟨k+(n+1), ?_⟩
        have left : (n+1)*((n+1)+1) = (n+1)*(n+1)+(n+1) := Nat.mul_succ _ _
        have middle := congrArg (fun v => v+(n+1)) (Nat.succ_mul n (n+1))
        have right : (n*(n+1)+(n+1))+(n+1) = 2*(k+(n+1)) := by
          rw [hk, Nat.mul_add, Nat.two_mul (n+1), Nat.add_assoc]
        exact Eq.trans left (Eq.trans middle right)
  cases even with
  | intro k hk =>
    change n*(n+1) = 2*((n*(n+1))/2)
    rw [hk, Nat.mul_div_cancel_left k (show 0<2 by decide)]

theorem triangle_mono {a b : Nat} (h : a ≤ b) : triangle a ≤ triangle b := by
  have hprod := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  rw [product_eq_double_triangle a, product_eq_double_triangle b] at hprod
  exact Nat.le_of_mul_le_mul_left hprod (show 0<2 by decide)

theorem finite_bounds {z n s k : Nat}
    (hn : triangle n = z/100) (hs : triangle s = z/10) (hk : triangle k = z) :
    n < 17 ∧ s < 54 ∧ k < 166 ∧ z < 13700 := by
  have low : 100*(z/100) ≤ z := Nat.mul_div_le z 100
  have high : z < 100*(z/100)+100 := by
    have hsuc : z/100 < z/100 + 1 := Nat.lt_succ_self _
    have hl := (Nat.div_lt_iff_lt_mul (show 0<100 by decide)).mp hsuc
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (z/100) 100] at hl
    exact hl
  have dlow := Nat.mul_le_mul_left 2 low
  have dhigh := Nat.mul_lt_mul_of_pos_left high (show 0<2 by decide)
  rw [Nat.mul_left_comm 2 100] at dlow
  rw [Nat.mul_add, Nat.mul_left_comm 2 100] at dhigh
  have hl : 100*(n*(n+1)) ≤ k*(k+1) := by
    rw [product_eq_double_triangle n, product_eq_double_triangle k, hn, hk]
    exact dlow
  have hu : k*(k+1) < 100*(n*(n+1))+200 := by
    rw [product_eq_double_triangle n, product_eq_double_triangle k, hn, hk]
    exact dhigh
  have nn := NatGap.two_digit_index_bound n k hl hu
  have pn := triangle_mono nn
  rw [hn] at pn
  change z/100 ≤ 136 at pn
  have hz : z < 13700 :=
    (Nat.div_lt_iff_lt_mul (show 0<100 by decide)).mp (show z/100<137 from Nat.lt_succ_of_le pn)
  have mid : z/10 < 1370 := (Nat.div_lt_iff_lt_mul (show 0<10 by decide)).mpr hz
  have sm : s < 54 := by
    cases Nat.lt_or_ge s 54 with
    | inl h => exact h
    | inr h =>
      have big := triangle_mono h
      rw [hs] at big
      change 1485 ≤ z/10 at big
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (show 1370 ≤ 1485 by decide) big)) mid)
  have km : k < 166 := by
    cases Nat.lt_or_ge k 166 with
    | inl h => exact h
    | inr h =>
      have big := triangle_mono h
      rw [hk] at big
      change 13861 ≤ z at big
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans (show 13700 ≤ 13861 by decide) big)) hz)
  exact ⟨Nat.lt_succ_of_le nn, sm, km, hz⟩

theorem triangle_ne_42 (k : Nat) : triangle k ≠ 42 := by
  intro h
  cases Nat.lt_or_ge k 9 with
  | inl small =>
    have low := triangle_mono (show k ≤ 8 from Nat.le_of_lt_succ small)
    rw [h] at low
    exact (show ¬42≤36 by decide) low
  | inr large =>
    have high := triangle_mono large
    rw [h] at high
    exact (show ¬45≤42 by decide) high

#print axioms product_eq_double_triangle
#print axioms finite_bounds
#print axioms triangle_ne_42
end A087597.ChainGeometry


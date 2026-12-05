import Rule30TriangularRewind
import Rule30FrontRadii

/-! The first fifteen inverse rows of the genuine singleton are 12-periodic
from depth one. Two of them give a lag-eight discrepancy at nine residues
of an expanding strip on every dyadic row. -/

namespace W51.DyadicAncestors

open W51.Rewind

private def tailMask : ℕ → ℕ
  | 0 => 0x000 | 1 => 0xfff | 2 => 0x924 | 3 => 0x6db
  | 4 => 0xa28 | 5 => 0x5d7 | 6 => 0xb2c | 7 => 0x8e3
  | 8 => 0x820 | 9 => 0x7df | 10 => 0xa44 | 11 => 0x5bb
  | 12 => 0xa88 | 13 => 0x577 | 14 => 0xacc | 15 => 0x543
  | _ => 0

/-- Inverse-row candidates. The first digit is black; the next twelve repeat. -/
def ancestor (s : ℕ) : Row
  | 0 => true
  | n+1 => (tailMask s).testBit (n % 12)

private theorem tick_table : ∀ (s : Fin 15) (j : Fin 15),
    step (ancestor (s.val+1)) j.val = ancestor s.val j.val := by decide

private theorem tick (s : ℕ) (hs : s < 15) : step (ancestor (s+1)) = ancestor s := by
  funext d
  let i : Fin 15 := ⟨s, hs⟩
  cases d with
  | zero => exact tick_table i 0
  | succ d =>
    cases d with
    | zero => exact tick_table i 1
    | succ d =>
      cases d with
      | zero => exact tick_table i 2
      | succ n =>
        have h := tick_table i ⟨n%12+3, by omega⟩
        change xor ((tailMask (s+1)).testBit ((n%12+2)%12))
          ((tailMask (s+1)).testBit ((n%12+1)%12) || (tailMask (s+1)).testBit ((n%12)%12)) =
          (tailMask s).testBit ((n%12+2)%12) at h
        change xor ((tailMask (s+1)).testBit ((n+2)%12))
          ((tailMask (s+1)).testBit ((n+1)%12) || (tailMask (s+1)).testBit (n%12)) =
          (tailMask s).testBit ((n+2)%12)
        simpa only [show (n%12+2)%12 = (n+2)%12 by omega,
          show (n%12+1)%12 = (n+1)%12 by omega, Nat.mod_mod] using h

/-- The complete infinite spatial rows in the table invert the singleton through age 15. -/
theorem ancestors_exact (s : ℕ) (hs : s ≤ 15) : (back^[s]) (ancestor 0) = ancestor s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact (congrArg back (tick s (by omega)).symm).trans (back_step _)

private theorem residue_table : ∀ i : Fin 12,
    ((tailMask 7).testBit ((i.val+8)%12) ≠ (tailMask 15).testBit i.val) ↔
      (i.val+16)%12 ≠ 2 ∧ (i.val+16)%12 ≠ 6 ∧ (i.val+16)%12 ≠ 11 := by decide

/-- The two inverse rows differ at nine of twelve aligned sites. -/
theorem residue_mask (y : ℕ) (hy : 16 ≤ y) :
    (ancestor 7 (y-7) ≠ ancestor 15 (y-15)) ↔
      y%12 ≠ 2 ∧ y%12 ≠ 6 ∧ y%12 ≠ 11 := by
  obtain ⟨n, rfl⟩ : ∃ n, y = n+16 := ⟨y-16, by omega⟩
  rw [show n+16-7 = (n+8)+1 by omega, show n+16-15 = n+1 by omega]
  change ((tailMask 7).testBit ((n+8)%12) ≠ (tailMask 15).testBit (n%12)) ↔ _
  have h := residue_table ⟨n%12, Nat.mod_lt _ (by decide)⟩
  change ((tailMask 7).testBit ((n%12+8)%12) ≠ (tailMask 15).testBit (n%12)) ↔
    (n%12+16)%12 ≠ 2 ∧ (n%12+16)%12 ≠ 6 ∧ (n%12+16)%12 ≠ 11 at h
  simpa only [show (n%12+8)%12 = (n+8)%12 by omega,
    show (n%12+16)%12 = (n+16)%12 by omega] using h

/-- The genuine row read westward from its moving black right edge. -/
def actual (t : ℕ) : Row := fun d => Rule30.state t ((t : ℤ) - (d : ℤ))

private theorem actual_zero : actual 0 = ancestor 0 := by
  funext d
  cases d with
  | zero => rfl
  | succ j =>
    have outside : actual 0 (j+1) = false :=
      W51.Rule30Strip.left_exterior 0 ((0 : ℤ) - ((j+1 : ℕ) : ℤ)) (by omega)
    exact outside.trans (by simp [ancestor, tailMask])

private theorem actual_tick (t : ℕ) : actual (t+1) = step (actual t) := by
  funext d
  cases d with
  | zero =>
    change Rule30.state (t+1) (((t+1 : ℕ) : ℤ) - 0) = Rule30.state t ((t : ℤ)-0)
    simp only [sub_zero, W51.TwoFronts.right_edge]
  | succ d =>
    cases d with
    | zero =>
      change Rule30.state (t+1) (((t+1 : ℕ) : ℤ)-1) =
        xor (Rule30.state t ((t : ℤ)-1)) (Rule30.state t ((t : ℤ)-0))
      rw [show ((t+1 : ℕ) : ℤ)-1 = (t : ℤ) by omega, Rule30.state_succ, Rule30.step,
        W51.TwoFronts.right_exterior t ((t : ℤ)+1) (by omega), Bool.or_false, sub_zero]
    | succ d =>
      change Rule30.state (t+1) (((t+1 : ℕ) : ℤ)-((d+2 : ℕ) : ℤ)) =
        xor (actual t (d+2)) (actual t (d+1) || actual t d)
      rw [Rule30.state_succ, Rule30.step]
      unfold actual
      rw [show ((t+1 : ℕ) : ℤ)-((d+2 : ℕ) : ℤ)-1 = (t : ℤ)-((d+2 : ℕ) : ℤ) by omega,
        show ((t+1 : ℕ) : ℤ)-((d+2 : ℕ) : ℤ)+1 = (t : ℤ)-(d : ℤ) by omega,
        show ((t+1 : ℕ) : ℤ)-((d+2 : ℕ) : ℤ) = (t : ℤ)-((d+1 : ℕ) : ℤ) by omega]

private theorem actual_add (t s : ℕ) : actual (t+s) = (step^[s]) (actual t) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [Nat.add_succ, actual_tick, Function.iterate_succ_apply', ih]

private theorem backs_local (s : ℕ) (a b : Row) (d : ℕ) (h : ∀ j ≤ d, a j = b j) :
    (back^[s]) a d = (back^[s]) b d := by
  induction s generalizing a b d with
  | zero => exact h d (by omega)
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact back_local _ _ d (fun j hj => ih a b j (fun i hi => h i (by omega)))

private theorem recover (H D s j : ℕ) (time : s ≤ H) (listed : s ≤ 15) (inside : j ≤ D)
    (returned : ∀ i ≤ D, actual H i = ancestor 0 i) : actual (H-s) j = ancestor s j := by
  have advance : (step^[s]) (actual (H-s)) = actual H := by
    simpa only [Nat.sub_add_cancel time] using (actual_add (H-s) s).symm
  have restore : (back^[s]) (actual H) = actual (H-s) := by
    rw [← advance]
    exact (show Function.LeftInverse back step from back_step).iterate s _
  calc
    actual (H-s) j = (back^[s]) (actual H) j := (congrFun restore j).symm
    _ = (back^[s]) (ancestor 0) j := backs_local s _ _ j (fun i hi => returned i (by omega))
    _ = ancestor s j := congrFun (ancestors_exact s listed) j

/-- A genuine prefix return through depth D gives the exact spatial lag-eight mask. -/
theorem lagEight_of_return (H D y : ℕ) (time : 15 ≤ H) (hy : 16 ≤ y) (fits : y-7 ≤ D)
    (returned : ∀ i ≤ D, actual H i = ancestor 0 i) :
    (Rule30.state (H-7) ((H : ℤ)-(y : ℤ)) ≠ Rule30.state (H-15) ((H : ℤ)-(y : ℤ))) ↔
      y%12 ≠ 2 ∧ y%12 ≠ 6 ∧ y%12 ≠ 11 := by
  have seven := recover H D 7 (y-7) (by omega) (by decide) fits returned
  have fifteen := recover H D 15 (y-15) time (by decide) (by omega) returned
  unfold actual at seven fifteen
  rw [show ((H-7 : ℕ) : ℤ)-((y-7 : ℕ) : ℤ) = (H : ℤ)-(y : ℤ) by omega] at seven
  rw [show ((H-15 : ℕ) : ℤ)-((y-15 : ℕ) : ℤ) = (H : ℤ)-(y : ℤ) by omega] at fifteen
  rw [seven, fifteen]
  exact residue_mask y hy

/-- Every positive depth in the guaranteed returning prefix at a dyadic age is white. -/
theorem returned_positive (k j : ℕ) (positive : 0<j) (inside : j≤k) :
    actual (2^k) j = false := by
  have h : actual (2^k) = (step^[2^k]) (ancestor 0) := by
    simpa only [Nat.zero_add, actual_zero] using actual_add 0 (2^k)
  have bit := (congrFun h j).trans (step_pow_two k (ancestor 0) j inside)
  cases j with
  | zero => omega
  | succ n => simpa [ancestor, tailMask] using bit

/-- On every dyadic row 2^k this exact nine-of-twelve discrepancy pattern holds
unconditionally at sites 2^k-y for 16 ≤ y ≤ k+7. -/
theorem lagEight_dyadic (k y : ℕ) (hk : 4 ≤ k) (hy : 16 ≤ y) (fit : y ≤ k+7) :
    (Rule30.state (2^k-7) (((2^k : ℕ) : ℤ)-(y : ℤ)) ≠
      Rule30.state (2^k-15) (((2^k : ℕ) : ℤ)-(y : ℤ))) ↔
      y%12 ≠ 2 ∧ y%12 ≠ 6 ∧ y%12 ≠ 11 := by
  have size : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  apply lagEight_of_return (2^k) k y (by omega) hy (by omega)
  intro j hj
  have h : actual (2^k) = (step^[2^k]) (ancestor 0) := by
    simpa only [Nat.zero_add, actual_zero] using actual_add 0 (2^k)
  exact (congrFun h j).trans (step_pow_two k (ancestor 0) j hj)

/-- If a return reaches the center's test depth, two center ages eight ticks
apart disagree whenever the sampling age is 4 or 8 modulo 12. -/
theorem center_lagEight_of_return (H : ℕ) (hy : 16 ≤ H) (phase : H%12 = 4 ∨ H%12 = 8)
    (returned : ∀ i ≤ H-7, actual H i = ancestor 0 i) :
    Rule30.centerColumn (H-7) ≠ Rule30.centerColumn (H-15) := by
  have h := (lagEight_of_return H (H-7) H (by omega) hy (by omega) returned).mpr (by omega)
  simpa only [sub_self, Rule30.centerColumn] using h

end W51.DyadicAncestors

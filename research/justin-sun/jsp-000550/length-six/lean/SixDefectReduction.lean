import GeneralDefect

/-! Exact length-six defect values and the four disjoint coefficient cases for
the centered cubic. The interval starts need only be strictly ordered. -/
namespace JSP550Six
open Finset JSP550Defect JSP550General

/-- The only possible product/LCM defects for six consecutive positive integers. -/
theorem six_defect_values (n : ℕ) :
    blockDefect n 6 = 12 ∨ blockDefect n 6 = 24 ∨
    blockDefect n 6 = 60 ∨ blockDefect n 6 = 120 := by
  obtain ⟨hlo,hhi⟩ := defect_sandwich n 6
  rw [show blockDefect 0 6 = 12 by decide +kernel] at hlo
  rw [show (6-1 : ℕ).factorial = 120 by decide] at hhi
  have ht : blockDefect n 6 < 121 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hhi)
  have all : ∀ d : Fin 121, 12 ∣ d.val → d.val ∣ 120 →
      d.val = 12 ∨ d.val = 24 ∨ d.val = 60 ∨ d.val = 120 := by decide +kernel
  exact all ⟨_,ht⟩ hlo hhi

/-- The recursive defect is the literal natural quotient of the product by the LCM. -/
theorem six_quotient (n : ℕ) : blockProduct n 6 / lcmInterval n 6 = blockDefect n 6 := by
  have hn : lcmInterval n 6 ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro j hj
    have h := (Finset.mem_Ioc.mp hj).1
    exact Nat.ne_of_gt (by change 0 < j; omega)
  rw [blockProduct_eq, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hn)]

/-- Witness starts for all four defect values. -/
theorem six_defects_attained :
    blockDefect 0 6 = 12 ∧ blockDefect 2 6 = 24 ∧
    blockDefect 4 6 = 60 ∧ blockDefect 14 6 = 120 := by decide +kernel

inductive Ratio where
  | two | fiveHalves | five | ten
  deriving DecidableEq

def Ratio.holds (q : Ratio) (early late : ℕ) : Prop :=
  match q with
  | .two => late = 2 * early
  | .fiveHalves => 2 * late = 5 * early
  | .five => late = 5 * early
  | .ten => late = 10 * early

private theorem product_equations {n m : ℕ} (hnm : n < m)
    (heq : lcmInterval m 6 = lcmInterval n 6) :
    blockProduct m 6 = 2 * blockProduct n 6 ∨
    2 * blockProduct m 6 = 5 * blockProduct n 6 ∨
    blockProduct m 6 = 5 * blockProduct n 6 ∨
    blockProduct m 6 = 10 * blockProduct n 6 := by
  have hn := blockProduct_eq n 6
  have hm := blockProduct_eq m 6
  rw [heq] at hm
  have hlt := blockProduct_strict n m 5 hnm
  change blockProduct n 6 < blockProduct m 6 at hlt
  rcases six_defect_values n with hn' | hn' | hn' | hn' <;>
    rcases six_defect_values m with hm' | hm' | hm' | hm' <;>
    rw [hn'] at hn <;> rw [hm'] at hm <;> omega

private theorem ratio_unique {s t : Ratio} {early late : ℕ} (hlt : early < late)
    (hs : s.holds early late) (ht : t.holds early late) : s = t := by
  cases s <;> cases t <;> first | rfl | (simp only [Ratio.holds] at hs ht; omega)

/-- Every ordered equal-LCM pair satisfies exactly one of the four ratios. -/
theorem six_collision_unique {n m : ℕ} (hnm : n < m)
    (heq : lcmInterval m 6 = lcmInterval n 6) :
    ∃! q : Ratio, q.holds (blockProduct n 6) (blockProduct m 6) := by
  have hlt : blockProduct n 6 < blockProduct m 6 := blockProduct_strict n m 5 hnm
  have select (q : Ratio) (hq : q.holds (blockProduct n 6) (blockProduct m 6)) :
      ∃! s : Ratio, s.holds (blockProduct n 6) (blockProduct m 6) :=
    ⟨q,hq,fun _ hs => ratio_unique hlt hs hq⟩
  rcases product_equations hnm heq with h | h | h | h
  · exact select .two h
  · exact select .fiveHalves h
  · exact select .five h
  · exact select .ten h

def squaredCenter (n : ℕ) : ℤ := (2*(n : ℤ)+7)^2

def cubic (X : ℤ) : ℤ := (X-1)*(X-9)*(X-25)

/-- The centered integer cubic is 2^6 times the original six-term product. -/
theorem centered_identity (n : ℕ) :
    cubic (squaredCenter n) = 64 * (blockProduct n 6 : ℤ) := by
  simp only [cubic, squaredCenter, blockProduct, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one, Nat.cast_ofNat]
  ring

theorem centered_equation_iff (a b n m : ℕ) :
    (a : ℤ) * cubic (squaredCenter m) = (b : ℤ) * cubic (squaredCenter n) ↔
    a * blockProduct m 6 = b * blockProduct n 6 := by
  rw [centered_identity, centered_identity, mul_left_comm (a : ℤ) 64,
    mul_left_comm (b : ℤ) 64, mul_right_inj' (by decide : (64 : ℤ) ≠ 0)]
  norm_cast

def Ratio.coefficients : Ratio → ℕ × ℕ
  | .two => (1,2)
  | .fiveHalves => (2,5)
  | .five => (1,5)
  | .ten => (1,10)

/-- The four centered plane cubics exhaust each ordered collision uniquely. -/
theorem six_centered_collision_unique {n m : ℕ} (hnm : n < m)
    (heq : lcmInterval m 6 = lcmInterval n 6) :
    ∃! q : Ratio, (q.coefficients.1 : ℤ) * cubic (squaredCenter m) =
      (q.coefficients.2 : ℤ) * cubic (squaredCenter n) := by
  have bridge (q : Ratio) :
      (q.coefficients.1 : ℤ) * cubic (squaredCenter m) =
        (q.coefficients.2 : ℤ) * cubic (squaredCenter n) ↔
        q.holds (blockProduct n 6) (blockProduct m 6) := by
    rw [centered_equation_iff]
    cases q <;> simp [Ratio.coefficients, Ratio.holds]
  obtain ⟨q,hq,hu⟩ := six_collision_unique hnm heq
  exact ⟨q,(bridge q).mpr hq,fun s hs => hu s ((bridge s).mp hs)⟩

#print axioms six_quotient
#print axioms six_centered_collision_unique
#print axioms six_defect_values
#print axioms six_defects_attained
#print axioms six_collision_unique
#print axioms centered_identity
#print axioms centered_equation_iff
end JSP550Six

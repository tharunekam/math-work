prelude
import RamseySqrtAlgebra

namespace Erdos77Sqrt

/-- Radius left after paying the nonnegative contribution of the degree errors. -/
def residualRadius (a b m : Nat) : Nat := Nat.sqrt ((radicand a b - m) / 3)

private def displacement (x s : Nat) : Nat := if s ≤ x then x-s else s-x

private theorem le_sqrt {u v : Nat} : u ≤ Nat.sqrt v ↔ u*u ≤ v :=
  ⟨fun h => Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le v),
   fun h => Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp
     (Nat.lt_of_le_of_lt h (Nat.lt_succ_sqrt v)))⟩

private theorem scalar_identity (a b x : Int) :
    3*x*(x-2*(a+b)) - (a-b)^2 =
    3*((x-(a+b))*(x-(a+b))) - 4*(a*a+a*b+b*b) := by
  have two (u : Int) : 2*u = u+u := by omega
  have three (u : Int) : 3*u = u+u+u := by omega
  have four (u : Int) : 4*u = u+u+u+u := by omega
  simp only [Int.pow_succ, Int.pow_zero, Int.mul_one, two, three, four, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]
  omega

private theorem displacement_square (x s : Nat) :
    ((x:Int)-(s:Int))*((x:Int)-(s:Int)) =
      ((displacement x s * displacement x s : Nat) : Int) := by
  unfold displacement
  by_cases h : s ≤ x
  · rw [if_pos h]
    have e : (x:Int)-(s:Int) = ((x-s:Nat):Int) := by omega
    rw [e]
    rfl
  · rw [if_neg h]
    have e : (x:Int)-(s:Int) = -((s-x:Nat):Int) := by omega
    rw [e, Int.neg_mul_neg]
    rfl

private theorem displacement_le {x s r : Nat} :
    displacement x s ≤ r ↔ s-r ≤ x ∧ x ≤ s+r := by
  unfold displacement
  split <;> omega

/-- Exact feasible interval of the signed-degree inequality with a uniform nonnegative
residual m. The budget check is necessary because natural subtraction truncates. -/
theorem residual_iff (a b m x : Nat) :
    3*(x:Int)*((x:Int)-2*((a:Int)+(b:Int))) + (m:Int) ≤ ((a:Int)-(b:Int))^2 ↔
      m ≤ radicand a b ∧ a+b-residualRadius a b m ≤ x ∧ x ≤ a+b+residualRadius a b m := by
  let d := displacement x (a+b)
  have hid := scalar_identity (a:Int) (b:Int) (x:Int)
  have ds : ((x:Int)-((a:Int)+(b:Int)))*((x:Int)-((a:Int)+(b:Int))) = ((d*d:Nat):Int) :=
    displacement_square x (a+b)
  rw [ds] at hid
  have cr : ((radicand a b:Int)) = 4*((a:Int)*(a:Int)+(a:Int)*(b:Int)+(b:Int)*(b:Int)) := rfl
  rw [←cr] at hid
  calc
    _ ↔ 3*((d*d:Nat):Int) + (m:Int) ≤ ((radicand a b):Int) := by omega
    _ ↔ d*d*3 + m ≤ radicand a b := by rw [Int.mul_comm 3]; exact Int.ofNat_le
    _ ↔ m ≤ radicand a b ∧ d*d*3 ≤ radicand a b-m := by omega
    _ ↔ m ≤ radicand a b ∧ d*d ≤ (radicand a b-m)/3 :=
      and_congr_right fun _ => (Nat.le_div_iff_mul_le (by decide : 0 < 3)).symm
    _ ↔ m ≤ radicand a b ∧ d ≤ residualRadius a b m :=
      and_congr_right fun _ => le_sqrt.symm
    _ ↔ _ := and_congr_right fun _ => displacement_le

/-- If the retained residual fits the budget, the upper endpoint is attained by the
scalar inequality. No graph-realizability assumption is made. -/
theorem residual_endpoint {a b m : Nat} (hm : m ≤ radicand a b) :
    let x := a+b+residualRadius a b m
    (3*(x:Int)*((x:Int)-2*((a:Int)+(b:Int))) + (m:Int) ≤ ((a:Int)-(b:Int))^2) ∧
      ¬(3*((x+1:Nat):Int)*(((x+1:Nat):Int)-2*((a:Int)+(b:Int))) + (m:Int) ≤ ((a:Int)-(b:Int))^2) := by
  constructor
  · apply (residual_iff a b m _).2
    exact ⟨hm, by omega, Nat.le_refl _⟩
  · intro h
    have upper := ((residual_iff a b m _).1 h).2.2
    omega

end Erdos77Sqrt

#print axioms Erdos77Sqrt.residual_iff
#print axioms Erdos77Sqrt.residual_endpoint

prelude
import Init.Omega
import Init.Data.Nat.Sqrt
import Init.Data.Int.Pow

namespace Erdos77Sqrt

/-- The radicand after multiplying the completed square by three. -/
def radicand (a b : Nat) : Nat := 4 * (a*a + a*b + b*b)

def radius (a b : Nat) : Nat := Nat.sqrt (radicand a b / 3)

def endpoint (a b : Nat) : Nat := a + b + radius a b

private theorem le_sqrt_iff (m n : Nat) : m ≤ Nat.sqrt n ↔ m*m ≤ n :=
  ⟨fun h => Nat.le_trans (Nat.mul_self_le_mul_self h) (Nat.sqrt_le n),
   fun h => Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt h (Nat.lt_succ_sqrt n)))⟩

/-- The two quadratic inequalities differ by an identically zero integer polynomial. -/
theorem completed_square (a b x : Int) :
    3*x*(x - 2*(a+b)) ≤ (a-b)^2 ↔
      3*((x-(a+b))*(x-(a+b))) ≤ 4*(a*a+a*b+b*b) := by
  have two (u : Int) : 2*u = u+u := by omega
  have three (u : Int) : 3*u = u+u+u := by omega
  have four (u : Int) : 4*u = u+u+u+u := by omega
  have h : 3*((x-(a+b))*(x-(a+b))) - 4*(a*a+a*b+b*b) =
      3*x*(x-2*(a+b)) - (a-b)^2 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.mul_one, two, three, four, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]
    omega
  omega

/-- All nonnegative integer solutions of the relaxed signed-degree inequality
are exactly 0 through this explicit integer square-root endpoint. -/
theorem scalar_iff (a b x : Nat) :
    3*(x:Int)*((x:Int) - 2*((a:Int)+(b:Int))) ≤ ((a:Int)-(b:Int))^2 ↔
      x ≤ endpoint a b := by
  by_cases hx : x ≤ a+b
  · have hn : 3*(x:Int)*((x:Int)-2*((a:Int)+(b:Int))) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    exact ⟨fun _ => by unfold endpoint; omega,
      fun _ => Int.le_trans hn (Int.sq_nonneg _)⟩
  · let m := x - (a+b)
    have hsub : (x:Int) - ((a:Int)+(b:Int)) = (m:Int) := by dsimp only [m]; omega
    calc
      _ ↔ 3*(((x:Int)-((a:Int)+(b:Int)))*((x:Int)-((a:Int)+(b:Int)))) ≤
          4*((a:Int)*a+(a:Int)*b+(b:Int)*b) := completed_square _ _ _
      _ ↔ m*m*3 ≤ radicand a b := by
        rw [hsub, Int.mul_comm 3]
        exact Int.ofNat_le
      _ ↔ m*m ≤ radicand a b / 3 := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).symm
      _ ↔ m ≤ radius a b := (le_sqrt_iff m (radicand a b / 3)).symm
      _ ↔ x ≤ endpoint a b := by dsimp only [m, endpoint]; omega

/-- The endpoint itself passes and its successor fails the scalar test. -/
theorem sharp_endpoint (a b : Nat) :
    let x := endpoint a b
    (3*(x:Int)*((x:Int)-2*((a:Int)+(b:Int))) ≤ ((a:Int)-(b:Int))^2) ∧
      ¬ (3*((x+1:Nat):Int)*(((x+1:Nat):Int)-2*((a:Int)+(b:Int))) ≤ ((a:Int)-(b:Int))^2) := by
  constructor
  · exact (scalar_iff a b _).2 (Nat.le_refl _)
  · intro h
    have bad := (scalar_iff a b _).1 h
    omega

/-- Larger numerical caps always give a weakly larger explicit endpoint. -/
theorem endpoint_mono {a b A B : Nat} (ha : a ≤ A) (hb : b ≤ B) :
    endpoint a b ≤ endpoint A B := by
  have p := Nat.mul_le_mul ha ha
  have q := Nat.mul_le_mul ha hb
  have r := Nat.mul_le_mul hb hb
  have hrad : radicand a b ≤ radicand A B := by unfold radicand; omega
  have hdiv : radicand a b / 3 ≤ radicand A B / 3 := by omega
  have hs : radius a b ≤ radius A B := (le_sqrt_iff _ _).2
    (Nat.le_trans (Nat.sqrt_le (radicand a b / 3)) hdiv)
  unfold endpoint
  omega

end Erdos77Sqrt

#print axioms Erdos77Sqrt.completed_square
#print axioms Erdos77Sqrt.scalar_iff
#print axioms Erdos77Sqrt.sharp_endpoint
#print axioms Erdos77Sqrt.endpoint_mono

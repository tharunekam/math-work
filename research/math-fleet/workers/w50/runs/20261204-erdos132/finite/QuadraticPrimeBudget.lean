import ImaginaryQuadraticInert
import Mathlib.Tactic

namespace Erdos132.QuadraticPrimeBudget

open Finset
open scoped BigOperators

/-- A polynomial bound in the variable quadratic coefficient. Its exponent
depends only on the number of inert primes needed in the argument. -/
def exponent : ℕ → ℕ
  | 0 => 0
  | k+1 => 1+3*exponent k

theorem twice_exponent (k : ℕ) : 2*exponent k+1=3^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [exponent,pow_succ,←ih]; omega

theorem effective_list (c k : ℕ) (positive : 0<c) :
    ∃ P : Finset ℕ, P.card=k ∧ (∏ p∈P,p)≤(4*c)^exponent k ∧
      ∀ p∈P,p.Prime ∧ p%4=3 ∧ ∃ r : ℤ,(p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬(p:ℤ) ∣ r := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp [exponent],by simp⟩
  | succ k ih =>
    obtain ⟨P,cardP,size,eligible⟩ := ih
    obtain ⟨p,new,small,prime,mod4,root⟩ := ImaginaryQuadraticInert.fresh_bounded c positive P
    have norm : (∏ q∈P,max 1 q)=(∏ q∈P,q) :=
      prod_congr rfl (fun q hq => max_eq_right (eligible q hq).1.one_le)
    rw [norm] at small
    refine ⟨insert p P,by simp [new,cardP],?_,?_⟩
    · rw [prod_insert new,exponent]
      calc
        _ ≤ (4*c*(∏ q∈P,q)^2)*(∏ q∈P,q) := Nat.mul_le_mul_right _ small
        _ = 4*c*(∏ q∈P,q)^3 := by ring
        _ ≤ 4*c*((4*c)^exponent k)^3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 3)
        _ = _ := by rw [pow_add,pow_one,Nat.mul_comm 3 (exponent k),pow_mul]
    · intro q hq
      rcases mem_insert.mp hq with rfl | old
      · exact ⟨prime,mod4,root⟩
      · exact eligible q old

theorem effective_squared_list (c k : ℕ) (positive : 0<c) :
    ∃ P : Finset ℕ, P.card=k ∧ (∏ p∈P,p^2)≤(4*c)^(2*exponent k) ∧
      ∀ p∈P,p.Prime ∧ p%4=3 ∧ ∃ r : ℤ,(p:ℤ) ∣ r^2-(c:ℤ) ∧ ¬(p:ℤ) ∣ r := by
  obtain ⟨P,count,h,primes⟩ := effective_list c k positive
  refine ⟨P,count,?_,primes⟩
  rw [←prod_pow,Nat.mul_comm 2 (exponent k),pow_mul]
  exact Nat.pow_le_pow_left h 2

end Erdos132.QuadraticPrimeBudget

#print axioms Erdos132.QuadraticPrimeBudget.twice_exponent
#print axioms Erdos132.QuadraticPrimeBudget.effective_list
#print axioms Erdos132.QuadraticPrimeBudget.effective_squared_list

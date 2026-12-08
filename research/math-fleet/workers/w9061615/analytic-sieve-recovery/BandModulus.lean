import BandBudget
import FractionalArithmetic

/-! Bound the truncation modulus accumulated over the top and tail bands. -/

namespace Fleet687.Bonferroni

open Finset Nat

def fractionalWheel : ℕ := (2^131072)^(2*(2^131072+1))

private theorem linear_dyadic_cost (m : ℕ) :
    (∑ j∈range m,(8+j)*2^(m-j))+2*(m+9)=18*2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have twice : (∑ j∈range m,(8+j)*2^(m+1-j)) =
        2*(∑ j∈range m,(8+j)*2^(m-j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [show m+1-j=(m-j)+1 by omega,pow_succ]
      ring
    rw [sum_range_succ,twice,show m+1-m=1 by omega,pow_one,pow_succ]
    omega

theorem variable_top_modulus (x c m : ℕ) :
    (∏ j∈range 10,(bandCap x c m j)^(2*bandOrder c m j)) ≤ 2^(170200*(c*2^m)) := by
  have bounds (j : ℕ) (hj : j∈range 10) :
      (bandCap x c m j)^(2*bandOrder c m j) ≤ 2^((topEdge j*(2*topHalfOrder j))*(c*2^m)) := by
    have small := mem_range.mp hj
    calc _ ≤ (bandEnd c m j)^(2*bandOrder c m j) := Nat.pow_le_pow_left (min_le_right ..) _
         _ = _ := by
           rw [band_end_front c m j (by omega),bandOrder,if_pos small,←pow_mul]
           congr 1
           ring
  calc _ ≤ ∏ j∈range 10,(2:ℕ)^((topEdge j*(2*topHalfOrder j))*(c*2^m)) :=
           prod_le_prod' bounds
       _ = 2^((∑ j∈range 10,topEdge j*(2*topHalfOrder j))*(c*2^m)) := by
           rw [prod_pow_eq_pow_sum,Finset.sum_mul]
       _ = _ := by
           have count : (∑ j∈range 10,topEdge j*(2*topHalfOrder j))=170200 := by decide
           rw [count]

theorem variable_tail_modulus (x c m : ℕ) :
    (∏ j∈range m,(bandCap x c m (10+j))^(2*bandOrder c m (10+j))) ≤ 2^(1152*(c*2^m)) := by
  have bounds (j : ℕ) (hj : j∈range m) :
      (bandCap x c m (10+j))^(2*bandOrder c m (10+j)) ≤
      2^((64*c)*((8+j)*2^(m-j))) := by
    have small := mem_range.mp hj
    have ord : 2*bandOrder c m (10+j)≤8+j := by
      simp only [bandOrder,if_neg (by omega : ¬10+j<10),if_pos (by omega : 10+j<10+m),
        show 10+j-10=j by omega]
      omega
    calc _ ≤ (bandEnd c m (10+j))^(2*bandOrder c m (10+j)) := Nat.pow_le_pow_left (min_le_right ..) _
         _ ≤ (bandEnd c m (10+j))^(8+j) := Nat.pow_le_pow_right (by dsimp [bandEnd]; positivity) ord
         _ = _ := by rw [band_end_tail,←pow_mul]; congr 1; ring
  have cost := linear_dyadic_cost m
  have less : (∑ j∈range m,(8+j)*2^(m-j)) ≤ 18*2^m := by omega
  calc _ ≤ ∏ j∈range m,(2:ℕ)^((64*c)*((8+j)*2^(m-j))) := prod_le_prod' bounds
       _ = 2^((64*c)*(∑ j∈range m,(8+j)*2^(m-j))) := by rw [prod_pow_eq_pow_sum,mul_sum]
       _ ≤ 2^((64*c)*(18*2^m)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ less)
       _ = _ := by congr 1; ring

theorem variable_modulus (x c m : ℕ) (small : c≤2048) :
    (2*x*∏ j∈range (10+m+1),(bandCap x c m j)^(2*bandOrder c m j))^65536 ≤
    (2*fractionalWheel*x)^65536*(bandEnd c m 0)^171352 := by
  let S := fun j => (bandCap x c m j)^(2*bandOrder c m j)
  have current : (∏ j∈range (10+m),S j) ≤ 2^(171352*(c*2^m)) := by
    rw [prod_range_add]
    calc _ ≤ 2^(170200*(c*2^m))*2^(1152*(c*2^m)) :=
           Nat.mul_le_mul (variable_top_modulus x c m) (variable_tail_modulus x c m)
         _ = _ := by rw [←pow_add]; congr 1; ring
  have last : bandEnd c m (10+m)=2^(64*c) := by rw [band_end_tail]; simp
  have limit : (2:ℕ)^(64*c)≤2^131072 := Nat.pow_le_pow_right (by decide) (by omega)
  have bottom : S (10+m)≤fractionalWheel := by
    dsimp only [S,bandCap,bandOrder,fractionalWheel]
    rw [last,if_neg (by omega : ¬10+m<10),if_neg (Nat.lt_irrefl _)]
    exact (Nat.pow_le_pow_left ((min_le_right ..).trans limit) _).trans
      (Nat.pow_le_pow_right (by positivity) (by omega))
  have full : (∏ j∈range (10+m+1),S j) ≤ 2^(171352*(c*2^m))*fractionalWheel := by
    rw [prod_range_succ]
    exact Nat.mul_le_mul current bottom
  have base : bandEnd c m 0 = 2^(65536*(c*2^m)) := by rfl
  have exponent : (((2:ℕ)^(171352*(c*2^m)))^65536) = (bandEnd c m 0)^171352 := by
    rw [base,←pow_mul,←pow_mul]; congr 1; ring
  calc _ ≤ (2*x*(2^(171352*(c*2^m))*fractionalWheel))^65536 :=
           Nat.pow_le_pow_left (Nat.mul_le_mul_left _ full) _
       _ = ((2*fractionalWheel*x)*2^(171352*(c*2^m)))^65536 := by
           congr 1
           ac_rfl
       _ = _ := by rw [mul_pow,exponent]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.variable_top_modulus
#print axioms Fleet687.Bonferroni.variable_tail_modulus
#print axioms Fleet687.Bonferroni.variable_modulus

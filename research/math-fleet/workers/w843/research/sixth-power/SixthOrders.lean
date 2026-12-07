import TerminalRanks

namespace Fleet687.Bonferroni

open Finset Nat

def initialTwos : TerminalMode → ℕ
  | .full => 0
  | .middle => 1
  | .high => 3

def sixthOrder (mode : TerminalMode) (j : ℕ) : ℕ :=
  if j=0 then 0 else if j≤initialTwos mode then 1 else if j<10 then 2 else 2+(j-1)/2

def sixthCoefficient : TerminalMode → ℕ
  | .full => 1543
  | .middle => 1159
  | .high => 871

theorem sixth_exponents (mode : TerminalMode) (m : ℕ) (hm : 10 ≤ m) :
    384*(∑ j ∈ range m,(2*sixthOrder mode j)*2^(m-j)) ≤ sixthCoefficient mode*2^m := by
  let E := fun n => ∑ j ∈ range n,(2*sixthOrder mode j)*2^(n-j)
  have rec (n : ℕ) (hn : 10≤n) : E (n+1) = 2*E n + (4+2*((n-1)/2))*2 := by
    have limit : initialTwos mode≤3 := by cases mode <;> decide
    have rank : sixthOrder mode n=2+(n-1)/2 := by
      simp only [sixthOrder,if_neg (show n≠0 by omega),if_neg (show ¬n≤initialTwos mode by omega),
        if_neg (show ¬n<10 by omega)]
    dsimp only [E]
    rw [sum_range_succ,mul_sum]
    apply congrArg₂ (·+·)
    · apply sum_congr rfl
      intro j member
      have jn := mem_range.mp member
      rw [show n+1-j=(n-j)+1 by omega,pow_succ]
      ring
    · rw [rank,show n+1-n=1 by omega]
      ring
  have identity (n : ℕ) (hn : 10 ≤ n) :
      384*E n+768*n+(if n%2=0 then 2560 else 2816)=sixthCoefficient mode*2^n := by
    induction n,hn using Nat.le_induction with
    | base => cases mode <;> decide
    | succ n hn ih =>
      have power : sixthCoefficient mode*2^(n+1) = 2*(sixthCoefficient mode*2^n) := by
        rw [pow_succ]
        ring
      rw [rec n hn,power]
      split_ifs at ih ⊢ <;> omega
  have pinned := identity m hm
  change 384*E m ≤ _
  omega

theorem sixth_modulus (mode : TerminalMode) (x m : ℕ) (hm : 10≤m) (cap : ℕ → ℕ)
    (scale : ∀ j<m,cap j≤2^(2^(m-j))) :
    (2*x*(∏ j ∈ range m,(cap j)^(2*sixthOrder mode j)))^384 ≤
     2^384*x^384*(blockScale m)^(sixthCoefficient mode) := by
  let E := ∑ j ∈ range m,(2*sixthOrder mode j)*2^(m-j)
  let T := ∏ j ∈ range m,(cap j)^(2*sixthOrder mode j)
  have bound : T≤2^E := by
    calc
      _ ≤ ∏ j ∈ range m, (2:ℕ)^((2*sixthOrder mode j)*2^(m-j)) := by
        apply prod_le_prod'
        intro j member
        calc _ ≤ (2^(2^(m-j)))^(2*sixthOrder mode j) :=
                   Nat.pow_le_pow_left (scale j (mem_range.mp member)) _
             _ = _ := by rw [← pow_mul,Nat.mul_comm (2^(m-j))]
      _ = _ := prod_pow_eq_pow_sum ..
  have raised : T^384 ≤ (blockScale m)^(sixthCoefficient mode) := by
    calc
      _ ≤ (2^E)^384 := Nat.pow_le_pow_left bound 384
      _ = 2^(384*E) := by rw [← pow_mul,Nat.mul_comm E]
      _ ≤ 2^(sixthCoefficient mode*2^m) :=
        Nat.pow_le_pow_right (by decide) (sixth_exponents mode m hm)
      _ = _ := by unfold blockScale; rw [← pow_mul,Nat.mul_comm]
  calc
    _ = (2^384*x^384)*T^384 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ raised

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_exponents
#print axioms Fleet687.Bonferroni.sixth_modulus

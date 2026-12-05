module
prelude
public import FrontierSymmetricCount

@[expose] public section
namespace Erdos41.FrontierQuadraticConstant
open FrontierGreedyGrowth

private theorem polynomial_comparison (n : Nat) :
    n^2*(n+1)*(n+2)*(n+3)+12*n≤(n+1)^3*(n+3)^2 := by
  by_cases zero : n=0
  · subst n; decide
  have q4 : 4≤(n+1)^2 := Nat.pow_le_pow_left (show 2≤n+1 by omega) 2
  have q3 : 3≤n+3 := by omega
  have lower : 12*n≤(n+1)^3*(n+3) := calc
    12*n=(n*4)*3 := by omega
    _≤((n+1)*(n+1)^2)*(n+3) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ n) q4) q3
    _=(n+1)^3*(n+3) := by
      change ((n+1)*(n+1)^2)*(n+3)=((n+1)^2*(n+1))*(n+3)
      ac_rfl
  have small : n^2*(n+1)≤(n+1)^3 :=
    Nat.mul_le_mul_right (n+1) (Nat.pow_le_pow_left (Nat.le_succ n) 2)
  have main := Nat.mul_le_mul_right (n+3) (Nat.mul_le_mul_right (n+2) small)
  have folded : (n+1)^3*(n+2)*(n+3)+(n+1)^3*(n+3)=(n+1)^3*(n+3)^2 := calc
    _=((n+1)^3*(n+3))*(n+2)+((n+1)^3*(n+3))*1 := by rw [Nat.mul_one]; ac_rfl
    _=((n+1)^3*(n+3))*(n+3) := by rw [←Nat.mul_add]
    _=_ := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]
  exact folded ▸ Nat.add_le_add main lower

theorem coordinate (n : Nat) : 12*value n≤(n+1)^3*(n+3)^2 :=
  Nat.le_trans (FrontierSymmetricCount.quintic n) (polynomial_comparison n)

/-- Uniform finite cubic minimax upper bound with leading quadratic
coefficient one twelfth. The denominator is kept integral throughout. -/
theorem minimax (q n : Nat) (hq : 0<q) : FrontierMinimax.numerator (12*q) n≤q*(n+2)^2 := by
  have pos : 0<12*q := Nat.mul_pos (by decide) hq
  apply (FrontierMinimax.numerator_iff (12*q) n _ pos).mpr
  have bound (i : Fin n) : value i.val≤FrontierMinimax.deadline (12*q) (q*(n+2)^2) (i.val+1) := by
    unfold FrontierMinimax.deadline
    apply (Nat.le_div_iff_mul_le pos).mpr
    have next : i.val+3≤n+2 := by omega
    have scaled := Nat.le_trans (coordinate i.val)
      (Nat.mul_le_mul_left ((i.val+1)^3) (Nat.pow_le_pow_left next 2))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left q scaled
  let f : (i : Fin n) → Fin (FrontierMinimax.deadline (12*q) (q*(n+2)^2) (i.val+1)+1) :=
    fun i => ⟨value i.val,Nat.lt_succ_of_le (bound i)⟩
  refine ⟨f,fun i j lt => strict _ _ lt,?_⟩
  have sub (a : Nat) (h : ∃i,(f i).val=a) : ∃i,value i=a := by
    obtain ⟨i,he⟩ := h
    exact ⟨i.val,he⟩
  exact fun u v hu hv => infinite_b3 u v (fun z h => sub z (hu z h)) (fun z h => sub z (hv z h))

end Erdos41.FrontierQuadraticConstant
#print axioms Erdos41.FrontierQuadraticConstant.coordinate
#print axioms Erdos41.FrontierQuadraticConstant.minimax

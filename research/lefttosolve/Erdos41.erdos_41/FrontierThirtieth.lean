module
prelude
public import FrontierSharpGreedy
public import Init.Grind

@[expose] public section
namespace Erdos41.FrontierThirtieth
open FrontierGreedyGrowth

private theorem expansion (n : Nat) :
    4*(n+1)^3*(n+5)^2 =
      (120*n+4*(n*(n+1)*(n+2)*(n+3)*(n+4))+5*(n*(n+1)*(n+2)*(n+3))) +
      (7*n^4+62*n^3+169*n^2+94*n+100) := by
  grind only

theorem coordinate (n : Nat) : 30*value n≤(n+1)^3*(n+5)^2 := by
  have upper := FrontierSharpGreedy.polynomial n
  have full : 120*value n≤4*(n+1)^3*(n+5)^2 := by rw [expansion]; omega
  rw [Nat.mul_assoc] at full
  omega

/-- Finite unprescribed minimax bound obtained from all four ordered
signed patterns on five earlier members. -/
theorem minimax (q n : Nat) (hq : 0<q) : FrontierMinimax.numerator (30*q) n≤q*(n+4)^2 := by
  have pos : 0<30*q := Nat.mul_pos (by decide) hq
  apply (FrontierMinimax.numerator_iff (30*q) n _ pos).mpr
  have bound (i : Fin n) : value i.val≤FrontierMinimax.deadline (30*q) (q*(n+4)^2) (i.val+1) := by
    unfold FrontierMinimax.deadline
    apply (Nat.le_div_iff_mul_le pos).mpr
    have next : i.val+5≤n+4 := by omega
    have scaled := Nat.le_trans (coordinate i.val)
      (Nat.mul_le_mul_left ((i.val+1)^3) (Nat.pow_le_pow_left next 2))
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left q scaled
  let f : (i : Fin n) → Fin (FrontierMinimax.deadline (30*q) (q*(n+4)^2) (i.val+1)+1) :=
    fun i => ⟨value i.val,Nat.lt_succ_of_le (bound i)⟩
  refine ⟨f,fun i j lt => strict _ _ lt,?_⟩
  have sub (a : Nat) (h : ∃i,(f i).val=a) : ∃i,value i=a := by
    obtain ⟨i,he⟩ := h
    exact ⟨i.val,he⟩
  exact fun u v hu hv => infinite_b3 u v (fun z h => sub z (hu z h)) (fun z h => sub z (hv z h))

end Erdos41.FrontierThirtieth
#print axioms Erdos41.FrontierThirtieth.coordinate
#print axioms Erdos41.FrontierThirtieth.minimax


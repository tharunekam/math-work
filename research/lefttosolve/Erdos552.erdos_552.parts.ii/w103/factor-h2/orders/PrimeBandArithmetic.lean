import InteriorOrders

/-! Every order in the prescribed square band fits the same prime lift on a subsequence of degrees. -/
namespace Ramsey552.PrimeBandArithmetic

def gap (c : Nat) := 2*((c+3)/2)+1

theorem gap_bounds {c : Nat} (hc : 4≤c) :
    c+3≤gap c ∧ gap c≤c+4 ∧ gap c+3≤2*(c+1) ∧ gap c%2=1 := by
  dsimp [gap];omega

/-- The lower square pays for k+3 full classes; the upper square fits in the ambient fiber graph. -/
theorem window {k c p : Nat} (hc : 4≤c) (prime_order : p=k+gap c) :
    (k+3)*p≤(k+c+1)^2 ∧ (k+c+3)^2≤p^2 := by
  have ⟨lo,hi,coef,_⟩ := gap_bounds hc
  have quadratic := Nat.mul_le_mul_right c hc
  have cscale := Nat.mul_le_mul_left 3 hi
  have base : 3*gap c≤(c+1)*(c+1) := by
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at *
    omega
  have linear := Nat.mul_le_mul_left k coef
  constructor
  · rw [prime_order]
    simp only [Nat.mul_add,Nat.add_mul,Nat.pow_two,Nat.one_mul,Nat.mul_one] at *
    grind
  · simp only [Nat.pow_two]
    exact Nat.mul_self_le_mul_self (by omega)

theorem pieces {k c p n : Nat} (hc : 4≤c) (prime_order : p=k+gap c) (lo : (k+c+1)^2≤n)
    (hi : n<(k+c+3)^2) : k+3≤n/p ∧ n≤p*p ∧ n.sqrt≤k+c+2 := by
  have ⟨f,b⟩ := window hc prime_order
  have hg := (gap_bounds hc).1
  have positive : 0<p := by omega
  have floor := (Nat.le_div_iff_mul_le positive).mpr (Nat.le_trans f lo)
  have sq : n.sqrt<k+c+3 := by
    apply Nat.lt_of_not_ge
    intro le
    have lower := Nat.mul_self_le_mul_self le
    have upper := Nat.sqrt_le n
    simp only [Nat.pow_two] at hi
    omega
  exact ⟨floor,by simpa only [Nat.pow_two] using Nat.le_trans (Nat.le_of_lt hi) b,by omega⟩

#print axioms window
#print axioms pieces
end Ramsey552.PrimeBandArithmetic

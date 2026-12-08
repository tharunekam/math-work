module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1191.ProfileGrowth

/-- The finite summation step for the reverse endpoint estimate. Here `a k`
is the normalized count at the kth geometric scale and `H` its partial sum.
The product bounds at each index force the square of `H` to grow linearly. -/
theorem prefix_square (a H : ℕ → ℚ) (lo hi : ℚ)
    (initial : 0 ≤ H 0) (nonneg : ∀ k, 0 ≤ a (k+1))
    (sum : ∀ k, H (k+1)=H k+a (k+1))
    (bands : ∀ k, lo ≤ a (k+1)*H (k+1) ∧ a (k+1)*H (k+1) ≤ hi) (k : ℕ) :
    0 ≤ H k ∧ H 0^2 + k*lo ≤ H k^2 ∧ H k^2 ≤ H 0^2+2*k*hi := by
  induction k with
  | zero => simp [initial]
  | succ k ih =>
    obtain ⟨hH,hL,hU⟩ := ih
    have split : H (k+1)^2-H k^2 = a (k+1)*H (k+1)+a (k+1)*H k := by rw [sum k]; ring
    have rest := mul_nonneg (nonneg k) hH
    have mono := mul_le_mul_of_nonneg_left (show H k ≤ H (k+1) by rw [sum k]; linarith only [nonneg k]) (nonneg k)
    have next : 0 ≤ H (k+1) := sum k ▸ add_nonneg hH (nonneg k)
    have L := (bands k).1
    have U := (bands k).2
    refine ⟨next, ?_, ?_⟩ <;> push_cast <;> linarith only [hL,hU,L,U,rest,mono,split]

/-- Explicit bounds on the squared normalized count at each positive index. -/
theorem normalized_count (a H : ℕ → ℚ) (lo hi : ℚ)
    (initial : 0 ≤ H 0) (lo0 : 0 ≤ lo) (nonneg : ∀ k, 0 ≤ a (k+1))
    (sum : ∀ k, H (k+1)=H k+a (k+1))
    (bands : ∀ k, lo ≤ a (k+1)*H (k+1) ∧ a (k+1)*H (k+1) ≤ hi) (k : ℕ) :
    lo^2 ≤ a (k+1)^2*(H 0^2+2*(k+1:ℕ)*hi) ∧
    a (k+1)^2*(H 0^2+(k+1:ℕ)*lo) ≤ hi^2 := by
  obtain ⟨hH,hL,hU⟩ := prefix_square a H lo hi initial nonneg sum bands (k+1)
  obtain ⟨L,U⟩ := bands k
  have sqL := pow_le_pow_left₀ lo0 L 2
  have sqU := pow_le_pow_left₀ (mul_nonneg (nonneg k) hH) U 2
  rw [mul_pow] at sqL sqU
  exact ⟨sqL.trans (mul_le_mul_of_nonneg_left hU (sq_nonneg _)),
    (mul_le_mul_of_nonneg_left hL (sq_nonneg _)).trans sqU⟩

end Erdos1191.ProfileGrowth

#print axioms Erdos1191.ProfileGrowth.prefix_square
#print axioms Erdos1191.ProfileGrowth.normalized_count

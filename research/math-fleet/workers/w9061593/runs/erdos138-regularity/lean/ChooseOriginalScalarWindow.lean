import Mathlib

namespace E138Regularity.PhysicalProbeSampling

/-- With D actual vector defects, a compact cyclic window has mean at
least 1/(1024 D) and excludes all balanced six-sum scalar errors. -/
theorem choose_original_scalar_window {p D : ℕ} (dp : 0 < D) (large : 1024*D ≤ p) :
    let L := p/(512*D)
    0 < L ∧ L ≤ p ∧ 4*D*(24*L+1) ≤ p ∧
      (1:ℝ)/(1024*(D:ℝ)) ≤ (L:ℝ)/p := by
  intro L
  let n := 512*D
  have np : 0 < n := Nat.mul_pos (by decide) dp
  have small : n ≤ p := by dsimp only [n]; omega
  have lp : 0 < L := Nat.div_pos small np
  have lp1 : 1 ≤ L := lp
  have prod : n*L ≤ p := by
    simpa only [L,n,Nat.mul_comm] using Nat.div_mul_le_self p n
  have residue : p%n+n*L=p := Nat.mod_add_div p n
  have place : n ≤ n*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n lp1
  have rem : p%n < n := Nat.mod_lt _ np
  have lower : p ≤ (1024*D)*L := by
    have bound : p ≤ n*L+n*L := by omega
    calc
      _ ≤ n*L+n*L := bound
      _ = _ := by dsimp only [n]; ring
  have core : D ≤ D*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left D lp1
  have localBound : 4*D*(24*L+1) ≤ n*L := by
    dsimp only [n]
    nlinarith only [core]
  refine ⟨lp,Nat.div_le_self p n,localBound.trans prod,?_⟩
  have den : 0 < (1024:ℝ)*(D:ℝ) := by exact_mod_cast Nat.mul_pos (show 0 < 1024 by decide) dp
  have pos : 0 < (p:ℝ) := by exact_mod_cast np.trans_le small
  apply (div_le_div_iff₀ den pos).mpr
  rw [one_mul,mul_comm (L:ℝ)]
  exact_mod_cast lower

end E138Regularity.PhysicalProbeSampling

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic

namespace Erdos132.RotationFrequencies

/-- The speed of template i is 2^i. Each pair of distinct templates has its
own nonzero speed gap, so a finite collection needs only one phase parameter. -/
def gap (i j : ℕ) : ℕ := 2^j-2^i

theorem gap_pos {i j : ℕ} (lt : i<j) : 0<gap i j := by
  unfold gap
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) lt)

private theorem gap_lt_of_top_lt {i j k l : ℕ} (kl : k<l) (jl : j<l) : gap i j<gap k l := by
  let m := max j k
  have jpow : (2:ℕ)^j ≤ 2^m := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left _ _)
  have kpow : (2:ℕ)^k ≤ 2^m := Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _)
  have bound : m+1 ≤ l := Nat.succ_le_of_lt (max_lt_iff.mpr ⟨jl,kl⟩)
  have step := Nat.pow_le_pow_right (by decide : 0<2) bound
  rw [pow_succ] at step
  have initial : 0 < (2:ℕ)^i := pow_pos (by decide) _
  have positive : 0 < (2:ℕ)^j := pow_pos (by decide) _
  unfold gap
  omega

theorem gap_injective {i j k l : ℕ} (ij : i<j) (kl : k<l) (same : gap i j=gap k l) :
    i=k ∧ j=l := by
  have jl : j=l := by
    rcases lt_trichotomy j l with less|eq|greater
    · exact ((gap_lt_of_top_lt kl less).ne same).elim
    · exact eq
    · exact ((gap_lt_of_top_lt ij greater).ne same.symm).elim
  subst l
  have ipow := Nat.pow_le_pow_right (by decide : 0<2) ij.le
  have kpow := Nat.pow_le_pow_right (by decide : 0<2) kl.le
  unfold gap at same
  refine ⟨?_,rfl⟩
  rcases lt_trichotomy i k with less|eq|greater
  · have smaller := Nat.pow_lt_pow_right (by decide : 1<2) less
    omega
  · exact eq
  · have smaller := Nat.pow_lt_pow_right (by decide : 1<2) greater
    omega

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.gap_pos
#print axioms Erdos132.RotationFrequencies.gap_injective

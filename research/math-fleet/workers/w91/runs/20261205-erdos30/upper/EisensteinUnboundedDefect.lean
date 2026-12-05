import EisensteinCyclicGap
import EisensteinGapConstruction

namespace W91.EisensteinCarry

/-- For arbitrarily large ranks, every set in its natural cycle has arbitrarily large
ordered-difference multiplicity defect. The canonical cycle has k(k−1)+1 elements. -/
theorem unbounded_cyclic_defect (R : ℕ) :
    ∃ k : ℕ, R ≤ k ∧ k % 3 = 2 ∧
      ∀ A : Finset (ZMod (k*(k-1)+1)), A.card = k →
        4*(R : ℤ) ≤ ∑ d : ZMod (k*(k-1)+1), |deficit A d| := by
  obtain ⟨B, hgap⟩ := norm_free_intervals (6*R+6)
  let K := B/3 + R + 1
  let k := 3*K+2
  let m := k*(k-1)+1
  have hk : 1 ≤ k := by dsimp [k]; omega
  have hk' : k - 1 = 3*K + 1 := by dsimp [k]; omega
  have hmod : 3 ∣ m := by
    refine ⟨3*K^2+3*K+1, ?_⟩
    dsimp only [m]
    rw [hk']
    dsimp only [k]
    ring
  have hm : (m : ℤ) = (k : ℤ) * ((k : ℤ)-1) + 1 := by
    simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  have hcenter : (B : ℤ) + 3*(R : ℤ) + 2 ≤ (k : ℤ)-1 ∧
      (k : ℤ)-1 ≤ (B : ℤ) + 3*(R : ℤ) + 4 := by
    dsimp [k, K]
    omega
  refine ⟨k, by dsimp [k, K]; omega, by dsimp [k]; omega, ?_⟩
  intro A hA
  let E := residueNorm A (coloring (modThree hmod))
  have hbound : 4*|E-((k : ℤ)-1)| ≤ 3*∑ d : ZMod m, |deficit A d| := by
    have h := cyclic_natural_modulus hmod A (by rw [hA]; exact hm)
    simpa only [hA] using h
  by_contra! hsmall
  have hleft := neg_le_abs (E-((k : ℤ)-1))
  have hright := le_abs_self (E-((k : ℤ)-1))
  let i := (E-(B : ℤ)-1).toNat
  have hi : i < 6*R+6 := by dsimp [i]; omega
  have he : E = ((B+i+1 : ℕ) : ℤ) := by dsimp [i]; omega
  exact hgap i hi _ _ he

end W91.EisensteinCarry

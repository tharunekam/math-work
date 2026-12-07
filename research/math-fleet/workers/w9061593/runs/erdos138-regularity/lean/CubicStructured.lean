import Good
import CubicInverseCore
import CubicParameters
import CubicTransport

namespace E138Regularity.Cubic

open E138Regularity Finset
open scoped BigOperators

private theorem balanced_bound (χ : ℕ → Fin 2) (M t : ℕ) : |balanced χ M t| ≤ 1 := by
  have h0 := density_nonneg χ M
  have h1 := density_le_one χ M
  unfold balanced
  split
  · split <;> apply abs_le.mpr <;> constructor <;> linarith
  · simp

/-- A failure of the exact registered three-dimensional cube bound for k=4
or k=5 yields a long genuine cyclic progression with averaged local
quadratic phase correlation. The constants are uniform in both cases. -/
theorem structured_orbit {k P M : ℕ} (hk : k=4 ∨ k=5) (hp : (P+1).Prime)
    (χ : ℕ → Fin 2) (scale : inverseCost ≤ Real.log ((P+1:ℕ):ℝ))
    (failure : ¬ cyclicMass (order k) P M χ <
      ((P+1:ℕ):ℝ)^(order k+1) * tolerance k^(2^order k)) :
    ∃ (L : ℕ) (q : ZMod (P+1)) (A B : ZMod (P+1) → ℝ),
      q ≠ 0 ∧ ((P+1:ℕ):ℝ)^(1/(2:ℝ)^280) ≤ (L:ℝ) ∧ L ≤ P+1 ∧
      ((P+1:ℕ):ℝ)*(L:ℝ)*Real.exp (-((2:ℝ)^280)) ≤
        ∑ a : ZMod (P+1), ‖∑ j ∈ range L,
          ((balanced χ M ((a+j • q).val) : ℝ):ℂ) *
            OMA.AP4Counting.quadraticPhase (A a) (B a) j‖ := by
  classical
  letI : Fact ((P+1).Prime) := ⟨hp⟩
  let f : ZMod (P+1) → ℝ := fun x => balanced χ M x.val
  have db := delta_bounds hk
  have cube : ((P+1:ℕ):ℝ)^4 * (tolerance k)^8 ≤ cyclicMass 3 P M χ := by
    rw [orders hk] at failure
    exact le_of_not_gt failure
  have raw : ((P+1:ℕ):ℝ)^4 * delta^8 ≤ OMA.AP4Counting.rawCubicSum f := calc
    _ ≤ ((P+1:ℕ):ℝ)^4 * (tolerance k)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ db.1.le db.2.1 _) (by positivity)
    _ ≤ cyclicMass 3 P M χ := cube
    _ = OMA.AP4Counting.rawCubicSum f := registered_cube_three P f
  have energy := OMA.AP4Counting.cubicEnergy_of_raw_sum f (delta^8)
    (by simpa only [ZMod.card] using raw)
  obtain ⟨L,q,A,B,hq,hl,hpL,hc⟩ :=
    OMA.AP4Counting.quasipolynomial_local_inverse f (fun x => balanced_bound χ M x.val)
      delta db.1 (db.2.1.trans db.2.2) scale energy
  have p1 : (1:ℝ) ≤ ((P+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ P+1)
  obtain ⟨length,bias⟩ := inverse_output p1 (Nat.cast_nonneg L) hl hc
  exact ⟨L,q,A,B,hq,length,hpL,bias⟩

end E138Regularity.Cubic

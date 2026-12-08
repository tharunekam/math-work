import TriangleContour
import TriangleIdentity
import TriangleMass
import TriangleResidues
import TrianglePowerBudget

/-!
# A prime in each sufficiently large forward 21/40 window, assuming RH

Dian Chen's triangular explicit-formula bounds, on their original 4.33.1
replay, are applied here at general endpoints. The real scale turns an
arbitrary left endpoint into an eightieth power.
-/

namespace Fleet687.Triangle

open ConjectureMachines.Semantics.Riemann
open WeightedStieltjes CubePrime Real Finset Filter

/-- The triangular window `(m^80, m^80 + m^42)` contains a prime. -/
theorem power_window (hRH : RiemannHypothesis) {m : ℝ} (hm : 100000 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m ^ 80 < (p : ℝ) ∧ (p : ℝ) < m ^ 80 + m ^ 42 := by
  let h := m ^ 42 / 2
  let x := m ^ 80 + h
  let b := m ^ 80 + m ^ 42
  let T := m ^ 38
  have hm1 : 1 ≤ m := by linarith
  have hm0 : 0 < m := by linarith
  have ha : x - h = m ^ 80 := by dsimp [x]; ring
  have hb : x + h = b := by dsimp [x, b, h]; ring
  have hh : 0 < h := by dsimp [h]; positivity
  have hlo : 1 ≤ x - h := by rw [ha]; exact one_le_pow₀ hm1
  have hT : 6 ≤ T := by
    have up : m ^ 1 ≤ m ^ 38 := pow_le_pow_right₀ hm1 (by decide : 1 ≤ 38)
    dsimp [T]
    rw [pow_one] at up
    linarith
  obtain ⟨U, hTU, _, hrem⟩ := exists_triangle_remainder_bound hRH hh hlo hT
  have hzero := triangle_residue_bound hRH hh (by linarith only [hlo] : h < x) hT hTU
  have bounds := budget (m := m) (b := b) (h := h) (T := T) hm rfl rfl rfl
  rw [← ha, ← hb] at bounds
  change |diff2 (fun y => psi1ContourRemainder y U) x h| ≤ _ at hrem
  have ident := triangle_explicit_identity x h U
  change psi1 (x + h) - 2 * psi1 x + psi1 (x - h) =
    h ^ 2 + (∑ ρ ∈ nontrivialZetaZerosUpTo U, diff2 (fun y => resZeroRho y ρ) x h).re +
    diff2 (fun y => psi1ContourRemainder y U) x h at ident
  have mass : h * (2 * sqrt (x + h) * log (x + h)) <
      psi1 (x + h) - 2 * psi1 x + psi1 (x - h) := by
    linarith only [bounds, ident, (abs_le.mp hzero).1, (abs_le.mp hrem).1]
  simpa only [ha, hb] using prime_of_large_triangle hh.le hlo mass

/-- The ordinary RH premise is sufficient for the precise natural gap inequality. -/
theorem natural_gap (hRH : RiemannHypothesis) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ (p - n) ^ 40 ≤ n ^ 21 := by
  apply eventually_atTop.2
  refine ⟨100000 ^ 80, ?_⟩
  intro n hn
  have hn' : (100000 : ℝ) ^ 80 ≤ n := by exact_mod_cast hn
  let m := (n : ℝ) ^ ((80 : ℝ)⁻¹)
  have hm0 : 0 ≤ m := rpow_nonneg (Nat.cast_nonneg n) _
  have power : m ^ 80 = (n : ℝ) := by
    calc
      m ^ 80 = ((n : ℝ) ^ ((80 : ℝ)⁻¹)) ^ (80 : ℝ) := (rpow_natCast _ 80).symm
      _ = (n : ℝ) ^ (((80 : ℝ)⁻¹) * 80) := (rpow_mul (Nat.cast_nonneg n) _ _).symm
      _ = n := by norm_num
  have hm : 100000 ≤ m := by
    by_contra! hlt
    have lt := pow_lt_pow_left₀ hlt hm0 (by decide : 80 ≠ 0)
    linarith only [lt, power, hn']
  obtain ⟨p, hp, prev, next⟩ := power_window hRH hm
  rw [power] at prev next
  have lt : n < p := by exact_mod_cast prev
  have gap : ((p - n : ℕ) : ℝ) ≤ m ^ 42 := by
    rw [Nat.cast_sub lt.le]
    linarith only [next]
  have raised := pow_le_pow_left₀ (Nat.cast_nonneg (p - n) : (0 : ℝ) ≤ _) gap 40
  have endpoint : (m ^ 42) ^ 40 = (n : ℝ) ^ 21 := by rw [← power]; ring
  rw [endpoint] at raised
  exact ⟨p, hp, lt, by exact_mod_cast raised⟩

end Fleet687.Triangle

#print axioms Fleet687.Triangle.power_window
#print axioms Fleet687.Triangle.natural_gap

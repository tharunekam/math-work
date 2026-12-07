import Rectangle
import Spectrum

namespace Erdos138Rectangle

open Finset OMA.E138Counting

noncomputable section

variable {P : ℕ}

/-- The natural initial interval `[0,n)` as distinct residues when `n ≤ P`. -/
def intervalEmbedding {n : ℕ} (hn : n ≤ P) : Fin n ↪ ZMod P where
  toFun i := (i.val : ZMod P)
  inj' := by
    intro i j eq
    apply Fin.ext
    have vals := congrArg ZMod.val eq
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hn),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hn)] using vals

def intervalSet (n : ℕ) (hn : n ≤ P) : Finset (ZMod P) := Finset.univ.map (intervalEmbedding hn)

@[simp] theorem interval_card (n : ℕ) (hn : n ≤ P) : (intervalSet n hn).card = n := by
  simp [intervalSet]

theorem difference_eq_pairs (n : ℕ) (hn : n ≤ P) (x : ZMod P) :
    differenceCount (intervalSet n hn) n x =
      ∑ u : Pair n, if x = point n u then (1 : ℕ) else 0 := by
  classical
  unfold differenceCount intervalSet
  simp only [Finset.sum_map, Fintype.sum_prod_type, point]
  rw [Finset.sum_comm]
  rfl

variable [NeZero P]

theorem triangle_eq_difference (n : ℕ) (hn : n ≤ P) (x : ZMod P) :
    triangle n x = (n : ℝ)⁻¹ * differenceCount (intervalSet n hn) n x := by
  rw [difference_eq_pairs, triangle]
  push_cast
  rfl

/-- Coefficients before the translating character. The denominator contains both the group order
and the interval cardinality, since `triangle` uses normalized difference multiplicity. -/
def windowEnergy (n : ℕ) (hn : n ≤ P) (ξ : ZMod P) : ℝ :=
  spectralEnergy (intervalSet n hn) ξ / ((P : ℝ) * n)

theorem windowEnergy_nonneg (n : ℕ) (hn : n ≤ P) (ξ : ZMod P) : 0 ≤ windowEnergy n hn ξ := by
  unfold windowEnergy spectralEnergy
  positivity

theorem windowEnergy_sum (n : ℕ) (hn : n ≤ P) (npos : 0 < n) :
    ∑ ξ : ZMod P, windowEnergy n hn ξ = 1 := by
  have pp : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  simp only [windowEnergy, ← Finset.sum_div, spectral_mass, interval_card]
  exact div_self (by positivity)

theorem triangle_synthesis (n : ℕ) (hn : n ≤ P) (npos : 0 < n) (x : ZMod P) :
    ∑ ξ : ZMod P, (windowEnergy n hn ξ : ℂ) * ZMod.stdAddChar ((x - (n : ZMod P)) * ξ) = (triangle n x : ℂ) := by
  have hp : (P : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have hnn : (n : ℂ) ≠ 0 := by exact_mod_cast npos.ne'
  calc
    _ = ((P : ℂ) * n)⁻¹ * ∑ ξ : ZMod P,
          (spectralEnergy (intervalSet n hn) ξ : ℂ) * ZMod.stdAddChar ((x - (n : ZMod P)) * ξ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ _
      unfold windowEnergy
      push_cast
      ring
    _ = _ := by
      rw [translated_difference_synthesis, triangle_eq_difference n hn]
      push_cast
      field_simp

/-- Absolute Fourier coefficients for the two-variable weight have total mass exactly one. -/
def rectangleCoefficient (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P) (ξ η : ZMod P) : ℂ :=
  (windowEnergy L hL ξ : ℂ) * (windowEnergy H hH η : ℂ) *
    ZMod.stdAddChar (-((L : ZMod P) * ξ + (H : ZMod P) * η))

theorem rectangleCoefficient_norm (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P) (ξ η : ZMod P) :
    ‖rectangleCoefficient L H hL hH ξ η‖ = windowEnergy L hL ξ * windowEnergy H hH η := by
  simp only [rectangleCoefficient, norm_mul, (ZMod.stdAddChar (N := P)).norm_apply,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (windowEnergy_nonneg L hL ξ),
    abs_of_nonneg (windowEnergy_nonneg H hH η), mul_one]

theorem rectangleCoefficient_mass (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) :
    ∑ ξ : ZMod P, ∑ η : ZMod P, ‖rectangleCoefficient L H hL hH ξ η‖ = 1 := by
  simp_rw [rectangleCoefficient_norm, ← Finset.mul_sum, windowEnergy_sum H hH hpos, mul_one]
  exact windowEnergy_sum L hL lpos

/-- Expansion in the exact modulation convention `χ(ξ*x + η*r)`. -/
theorem rectangle_synthesis (L H : ℕ) (hL : L ≤ P) (hH : H ≤ P)
    (lpos : 0 < L) (hpos : 0 < H) (x r : ZMod P) :
    (triangle L x : ℂ) * (triangle H r : ℂ) =
      ∑ ξ : ZMod P, ∑ η : ZMod P, rectangleCoefficient L H hL hH ξ η * ZMod.stdAddChar (ξ * x + η * r) := by
  rw [← triangle_synthesis L hL lpos, ← triangle_synthesis H hH hpos]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ξ _
  apply Finset.sum_congr rfl
  intro η _
  have phase : ZMod.stdAddChar ((x - (L : ZMod P)) * ξ) * ZMod.stdAddChar ((r - (H : ZMod P)) * η) =
      ZMod.stdAddChar (-((L : ZMod P) * ξ + (H : ZMod P) * η)) * ZMod.stdAddChar (ξ * x + η * r) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  unfold rectangleCoefficient
  linear_combination (windowEnergy L hL ξ : ℂ) * (windowEnergy H hH η : ℂ) * phase

#print axioms rectangle_synthesis
#print axioms rectangleCoefficient_mass
end
end Erdos138Rectangle

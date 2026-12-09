import CoreTwentyNineQuarticFiber
import ObserverProfile

namespace Erdos132.CoreTwentyNineQuarticFiberPhysical

open Finset Erdos132.PlanarGram Erdos132.ScaledTrilateration
open Erdos132.ReflectedSparse Erdos132.TrilaterationPolynomial
open Erdos132.CoreTwentyNineQuarticFiber
open scoped Classical

def firstPin (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩

/-- At either real root of the quartic chart, at most two sites have
all six spokes in the seven-value palette. -/
theorem observer_bound (p : Fin 6 → Plane) (scale t : ℝ)
    (nonzero : scale ≠ 0) (root : 1-8*t+30*t^2-56*t^3+37*t^4 = 0)
    (measuredCore : ∀ i j, i < j → sqDist (p i) (p j) = scale * palette t (core i j))
    (sites : Finset Plane)
    (old : ∀ z ∈ sites, ∀ i : Fin 6, ∃ color : Fin 7,
      sqDist z (p i) = scale * palette t color) : sites.card ≤ 2 := by
  have fieldRoot : (1 : ℝ) + (-8 : ℝ)*t + (30 : ℝ)*t^2 +
      (-56 : ℝ)*t^3 + (37 : ℝ)*t^4 = 0 := by nlinarith only [root]
  have h01 := measuredCore (0 : Fin 6) (1 : Fin 6) (by decide)
  have h02 := measuredCore (0 : Fin 6) (2 : Fin 6) (by decide)
  have h12 := measuredCore (1 : Fin 6) (2 : Fin 6) (by decide)
  change sqDist (p 0) (p 1) = scale * palette t 0 at h01
  change sqDist (p 0) (p 2) = scale * palette t 0 at h02
  change sqDist (p 1) (p 2) = scale * palette t 2 at h12
  have scaledArea :
      areaFactor (sqDist (p 0) (p 1)) (sqDist (p 0) (p 2)) (sqDist (p 1) (p 2)) =
      scale^2 * areaFactor (palette t 0) (palette t 0) (palette t 2) := by
    rw [h01, h02, h12]
    simp only [areaFactor] <;> ring
  have independent :
      areaFactor (sqDist (p 0) (p 1)) (sqDist (p 0) (p 2)) (sqDist (p 1) (p 2)) ≠ 0 := by
    rw [scaledArea]
    exact mul_ne_zero (pow_ne_zero 2 nonzero) (area_nonzero t fieldRoot)
  let profiles : Finset (Fin 3 → ℝ) :=
    {![scale * palette t 0, scale * palette t 3, scale * palette t 5],
     ![scale * palette t 0, scale * palette t 5, scale * palette t 3]}
  have few : profiles.card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  have covered : ∀ z ∈ sites, (fun i : Fin 3 => sqDist (p (firstPin i)) z) ∈ profiles := by
    intro z hz
    choose colors measured using old z hz
    have polynomialRoot : eval (at t) modulus = 0 := by rw [modulus_value]; exact fieldRoot
    have measuredNorm : eval (at t) (normTest (colors 0) (colors 1) (colors 2)) = 0 := by
      have physical := three_measured (p 0) (p 1) (p 2) z
      rw [h01, h02, h12, measured 0, measured 1, measured 2] at physical
      have scaled : scale^3 *
          (areaFactor (palette t 0) (palette t 0) (palette t 2) * palette t (colors 0) -
            normNumerator (palette t 0) (palette t 0) (palette t 2)
              (palette t (colors 0) - palette t (colors 1))
              (palette t (colors 0) - palette t (colors 2))) = 0 := by
        simp only [areaFactor, normNumerator] at physical ⊢
        linear_combination physical
      have reduced := (mul_eq_zero.mp scaled).resolve_left (pow_ne_zero 3 nonzero)
      simpa only [normTest, areaPolynomial, eval_sub, eval_mul, eval_area, eval_norm, palette_value]
        using reduced
    have measuredSpokes : ∀ pin : Fin 3, ∃ rank : Fin 7,
        eval (at t) (spokeTest (colors 0) (colors 1) (colors 2) pin rank) = 0 := by
      intro pin
      refine ⟨colors (lastPin pin), ?_⟩
      have h0 := measuredCore 0 (lastPin pin) (by dsimp [lastPin]; omega)
      have h1 := measuredCore 1 (lastPin pin) (by dsimp [lastPin]; omega)
      have h2 := measuredCore 2 (lastPin pin) (by dsimp [lastPin]; omega)
      have physical := scaled_spoke (p 0) (p 1) (p 2) z (p (lastPin pin))
      rw [h01, h02, h12, measured 0, measured 1, measured 2,
        h0, h1, h2, measured (lastPin pin)] at physical
      have scaled : scale^3 *
          (spokeNumerator (palette t 0) (palette t 0) (palette t 2)
              (palette t (colors 0) - palette t (colors 1))
              (palette t (colors 0) - palette t (colors 2))
              (palette t (core 0 (lastPin pin))) (palette t (core 1 (lastPin pin)))
              (palette t (core 2 (lastPin pin))) -
            areaFactor (palette t 0) (palette t 0) (palette t 2) *
              palette t (colors (lastPin pin))) = 0 := by
        simp only [spokeNumerator, normNumerator, areaFactor] at physical ⊢
        linear_combination -physical
      have reduced := (mul_eq_zero.mp scaled).resolve_left (pow_ne_zero 3 nonzero)
      simpa only [spokeTest, areaPolynomial, eval_sub, eval_mul, eval_area, eval_spoke, palette_value]
        using reduced
    have choices := classifies (colors 0) (colors 1) (colors 2) t polynomialRoot measuredNorm measuredSpokes
    have front (i : Fin 3) :
        sqDist (p (firstPin i)) z = scale * palette t (colors (firstPin i)) := by
      simpa only [sqDist, dist_comm z (p (firstPin i))] using measured (firstPin i)
    rcases choices with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have equal : (fun i : Fin 3 => sqDist (p (firstPin i)) z) =
          ![scale * palette t 0, scale * palette t 3, scale * palette t 5] := by
        funext i
        fin_cases i
        · simpa only [firstPin, h0] using front 0
        · simpa only [firstPin, h1] using front 1
        · simpa only [firstPin, h2] using front 2
      rw [equal]
      simp [profiles]
    · have equal : (fun i : Fin 3 => sqDist (p (firstPin i)) z) =
          ![scale * palette t 0, scale * palette t 5, scale * palette t 3] := by
        funext i
        fin_cases i
        · simpa only [firstPin, h0] using front 0
        · simpa only [firstPin, h1] using front 1
        · simpa only [firstPin, h2] using front 2
      rw [equal]
      simp [profiles]
  exact (Erdos132.ObserverProfile.card_le (fun i => p (firstPin i)) independent profiles covered).trans few

/-- A board containing this six-site field core has at most eight sites
when every outside spoke stays within its seven-value palette. -/
theorem extension_bound (p : Fin 6 → Plane) (injective : Function.Injective p)
    (scale t : ℝ) (nonzero : scale ≠ 0) (root : 1-8*t+30*t^2-56*t^3+37*t^4 = 0)
    (measuredCore : ∀ i j, i < j → sqDist (p i) (p j) = scale * palette t (core i j))
    (board : Finset Plane) (included : Finset.univ.image p ⊆ board)
    (old : ∀ z ∈ board \ Finset.univ.image p, ∀ i : Fin 6, ∃ color : Fin 7,
      sqDist z (p i) = scale * palette t color) : board.card ≤ 8 := by
  have outside := observer_bound p scale t nonzero root measuredCore _ old
  have six : (Finset.univ.image p).card = 6 := by
    rw [Finset.card_image_of_injective _ injective]
    simp
  have partition := Finset.card_sdiff_add_card_eq_card included
  omega

end Erdos132.CoreTwentyNineQuarticFiberPhysical

#print axioms Erdos132.CoreTwentyNineQuarticFiberPhysical.observer_bound
#print axioms Erdos132.CoreTwentyNineQuarticFiberPhysical.extension_bound

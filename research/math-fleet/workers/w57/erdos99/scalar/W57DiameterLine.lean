import Mathlib

namespace W57.DiameterLine

/-- The two frontier sets may share only the exceptional endpoints. Their
union has distinct candidate labels, all in the strip. -/
theorem frontier_card_budget {A Q : Type*} [DecidableEq A] [DecidableEq Q]
    (Fplus Fminus E : Finset A) (S : Finset Q) (label : A → Q)
    (hinj : Function.Injective label)
    (hstrip : (Fplus ∪ Fminus).image label ⊆ S)
    (hshared : Fplus ∩ Fminus ⊆ E) :
    Fplus.card + Fminus.card ≤ S.card + E.card := by
  have hu : (Fplus ∪ Fminus).card ≤ S.card := by
    calc
      (Fplus ∪ Fminus).card =
          ((Fplus ∪ Fminus).image label).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := Finset.card_le_card hstrip
  have hi := Finset.card_le_card hshared
  have hc := Finset.card_union_add_card_inter Fplus Fminus
  omega

/-- Combining the two diameter-free half-plane separator bounds. -/
theorem two_line_bounds (lam u up um fp fm strip unmat mat : ℕ)
    (hplus : lam ≤ up + fp) (hminus : lam ≤ um + fm)
    (hsources : up + um = u + unmat)
    (hfront : fp + fm ≤ strip + mat)
    (hends : unmat + mat = 2) :
    2 * lam ≤ u + strip + 2 := by omega

/-- A genuine optimum cannot have a large conflict matching deficiency. -/
theorem strip_deficiency (lam u s delta strip : ℕ)
    (hcount : u = s + delta) (hopt : delta + 1 ≤ lam)
    (hline : 2 * lam ≤ u + strip + 2) :
    u ≤ 2 * s + strip ∧ delta ≤ s + strip := by omega

/-- Conversely a sufficiently large deficiency forces a strict replacement. -/
theorem strict_replacement_budget (lam u s delta strip : ℕ)
    (hcount : u = s + delta) (hline : 2 * lam ≤ u + strip + 2)
    (hbig : s + strip + 1 ≤ delta) : lam ≤ delta := by omega

/-- The data-sensitive straddling-neighbor variant. -/
theorem seam_deficiency (lam u s delta seam : ℕ)
    (hcount : u = s + delta) (hopt : delta + 1 ≤ lam)
    (hline : 2 * lam ≤ u + seam + 4) :
    u ≤ 2 * s + seam + 2 ∧ delta ≤ s + seam + 2 := by omega

/-- Numeric coefficient in the phase average, with the two elementary
constant bounds supplied as hypotheses. -/
theorem coefficient_budget (D p r : ℝ) (hD : 160 ≤ D)
    (hp : p ≤ 22 / 7) (hr : 173 / 100 ≤ r) :
    (p + 4 / r) * D + 2 < (11 / 2) * D := by
  have hrpos : 0 < r := by linarith
  have hd : 0 ≤ D := by linarith
  have hdiv : 4 / r ≤ (400 / 173 : ℝ) := by
    apply (div_le_iff₀ hrpos).2
    linarith
  have hcoef : p + 4 / r ≤ (22 / 7 : ℝ) + 400 / 173 := by linarith
  calc
    (p + 4 / r) * D + 2 ≤ ((22 / 7 : ℝ) + 400 / 173) * D + 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right hcoef hd) 2
    _ < (11 / 2) * D := by linarith

end W57.DiameterLine

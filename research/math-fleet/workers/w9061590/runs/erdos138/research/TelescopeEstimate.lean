import Telescope

/-! Summing the finite two-colour expansion under a real linear functional. -/

namespace Erdos138TwoColour

open Finset

variable {A : Type*} {k : ℕ}

/-- The ordinary red correlation, with the centred function at `i`. -/
def redCorrelation (δ : ℝ) (F : A → Fin k → ℝ) (i : Fin k) (a : A) : ℝ :=
  F a i * ∏ j ∈ univ.erase i, if j < i then δ + F a j else δ

/-- The ordinary blue correlation before taking its negative sign. -/
def blueCorrelation (δ : ℝ) (F : A → Fin k → ℝ) (i : Fin k) (a : A) : ℝ :=
  F a i * ∏ j ∈ univ.erase i, if j < i then (1 - δ) - F a j else 1 - δ

/-- Both signs of the ordinary telescope have correlation factors bounded by one. -/
theorem ordinary_factor_bounds (δ : ℝ) (F : Fin k → ℝ)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hF : ∀ j, 0 ≤ δ + F j ∧ δ + F j ≤ 1) (i j : Fin k) :
    |if j < i then δ + F j else δ| ≤ 1 ∧
      |if j < i then (1 - δ) - F j else 1 - δ| ≤ 1 := by
  split_ifs <;> constructor <;> rw [abs_le] <;> constructor <;>
    linarith [(hF j).1, (hF j).2, hδ.1, hδ.2]

/-- The odd-length correlation, omitting `m` and centring at `i`. -/
def oddCorrelation (δ : ℝ) (F : A → Fin k → ℝ) (m i : Fin k) (a : A) : ℝ :=
  F a i * ∏ j ∈ (univ.erase i).erase m, oddFactor δ (F a) m i j

theorem ordinary_correlation_identity (L : (A → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (F : A → Fin k → ℝ) :
    L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      (∑ i, L (redCorrelation δ F i)) - ∑ i, L (blueCorrelation δ F i) := by
  have h : (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      (∑ i, redCorrelation δ F i) - ∑ i, blueCorrelation δ F i := by
    funext a
    rw [ordinary_telescope δ (F a)]
    simp only [Pi.sub_apply, Finset.sum_apply, redCorrelation, blueCorrelation,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [h, map_sub, map_sum, map_sum]

theorem odd_correlation_identity (hk : Odd k) (L : (A → ℝ) →ₗ[ℝ] ℝ)
    (δ : ℝ) (F : A → Fin k → ℝ) :
    L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      -(∑ m, ∑ i ∈ univ.erase m, L (oddCorrelation δ F m i)) := by
  have h : (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      -(∑ m, ∑ i ∈ univ.erase m, oddCorrelation δ F m i) := by
    funext a
    simp only [Pi.neg_apply, Finset.sum_apply, odd_telescope hk, oddCorrelation,
      neg_mul, Finset.sum_neg_distrib]
  simp only [h, map_neg, map_sum]

/-- Extract the constant baseline using the mass of the functional. -/
theorem centered_mean (L : (A → ℝ) →ₗ[ℝ] ℝ) (δ : ℝ) (F : A → Fin k → ℝ) :
    L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k)) =
      L (fun a => colourCount δ (F a)) - (δ ^ k + (1 - δ) ^ k) * L (fun _ => 1) := by
  have h (t : ℝ) : L (fun _ => t) = t * L (fun _ => 1) := by
    have hc : (fun _ : A => t) = t • (fun _ : A => (1 : ℝ)) := by
      funext a
      simp [smul_eq_mul]
    rw [hc, map_smul, smul_eq_mul]
  change L ((fun a => colourCount δ (F a)) - (fun _ => δ ^ k + (1 - δ) ^ k)) = _
  rw [map_sub, h]

private theorem uniform_sum_bound {I : Type*} (s : Finset I) (u : I → ℝ) (C : ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ C) : |∑ i ∈ s, u i| ≤ (s.card : ℝ) * C := by
  calc
    |∑ i ∈ s, u i| ≤ ∑ i ∈ s, |u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, C := Finset.sum_le_sum hu
    _ = (s.card : ℝ) * C := by simp [nsmul_eq_mul]

/-- If every constituent correlation has magnitude at most `C`, the ordinary
red/blue error has magnitude at most `2k C`. -/
theorem ordinary_aggregate_bound (L : (A → ℝ) →ₗ[ℝ] ℝ) (δ C : ℝ) (F : A → Fin k → ℝ)
    (hr : ∀ i, |L (redCorrelation δ F i)| ≤ C)
    (hb : ∀ i, |L (blueCorrelation δ F i)| ≤ C) :
    |L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k))| ≤ 2 * (k : ℝ) * C := by
  rw [ordinary_correlation_identity]
  have r := uniform_sum_bound univ (fun i => L (redCorrelation δ F i)) C (fun i _ => hr i)
  have b := uniform_sum_bound univ (fun i => L (blueCorrelation δ F i)) C (fun i _ => hb i)
  simp only [card_univ, Fintype.card_fin] at r b
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith

/-- In the odd-length expansion there is one correlation for each ordered
pair of distinct coordinates, all with the same outer sign. -/
theorem odd_aggregate_bound (hk : Odd k) (L : (A → ℝ) →ₗ[ℝ] ℝ)
    (δ C : ℝ) (F : A → Fin k → ℝ)
    (h : ∀ m i, i ≠ m → |L (oddCorrelation δ F m i)| ≤ C) :
    |L (fun a => colourCount δ (F a) - (δ ^ k + (1 - δ) ^ k))| ≤
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * C := by
  rw [odd_correlation_identity hk, abs_neg]
  have inner (m : Fin k) : |∑ i ∈ univ.erase m, L (oddCorrelation δ F m i)| ≤
      ((k - 1 : ℕ) : ℝ) * C := by
    simpa [Finset.card_erase_of_mem] using
      uniform_sum_bound (univ.erase m) (fun i => L (oddCorrelation δ F m i)) C
        (fun i hi => h m i (mem_erase.mp hi).1)
  simpa [mul_assoc] using uniform_sum_bound univ
    (fun m => ∑ i ∈ univ.erase m, L (oddCorrelation δ F m i)) (((k - 1 : ℕ) : ℝ) * C)
    (fun m _ => inner m)

/-- Real weighted expectation on a finite grid; the normalization `c` may
for example be the reciprocal of the square of the group order. -/
noncomputable def weightedGrid {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (w : I → J → ℝ) : (I × J → ℝ) →ₗ[ℝ] ℝ :=
  c • ∑ i, ∑ j, w i j • (LinearMap.proj (i, j))

theorem weightedGrid_apply {I J : Type*} [Fintype I] [Fintype J]
    (c : ℝ) (w : I → J → ℝ) (f : I × J → ℝ) :
    weightedGrid c w f = c * ∑ i, ∑ j, w i j * f (i, j) := by
  simp [weightedGrid, LinearMap.sum_apply, smul_eq_mul]

end Erdos138TwoColour

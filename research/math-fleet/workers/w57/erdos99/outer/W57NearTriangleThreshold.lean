import W57NearOptimizerTriangles
import Reduction.DensityBound

open Metric Set EuclideanGeometry
namespace W57.NearUnitTriangles

/-- The finite packing upper bound forces a diameter of at least 160 from 23,801 sites. -/
theorem diameter_ge_160_of_card {n : ℕ} {A : Finset ℝ²} (hn : 23801 ≤ n)
    (hcard : A.card = n) (hA : Erdos99.HasMinDist1 A) : 160 ≤ diam (A : Set ℝ²) := by
  have hs : (173205/100000 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hπ : Real.pi < (31416/10000 : ℝ) := by linarith only [Real.pi_lt_d4]
  have hκ : Real.pi/(2*Real.sqrt 3) < (23801/26244 : ℝ) := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hs,hπ]
  by_contra! hd
  have hsq := (sq_le_sq₀
    (by linarith only [show 0 ≤ diam (A : Set ℝ²) from diam_nonneg] : 0 ≤ diam (A : Set ℝ²)+2)
    (by norm_num : (0:ℝ) ≤ 162)).mpr (by linarith : diam (A : Set ℝ²)+2 ≤ 162)
  have hcap := (E99.DensityBound.card_le_density_mul_sq A hA.1).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity))
  rw [hcard] at hcap
  have hf := mul_lt_mul_of_pos_right hκ (by norm_num : 0 < (162:ℝ)^2)
  have hn' : (23801:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hcap,hf,hn']

/-- Every canonical optimal configuration of at least 23,801 planar sites contains
more than n/19 disjoint triples whose three sides lie between one and 1+8/D. -/
theorem optimizer_many_near_unit_triangles_of_card {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A) :
    ∃ ts : List (Finset ℝ²), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ T.card=3 ∧
        ∀ a ∈ T, ∀ b ∈ T, a ≠ b → dist a b ∈ Set.Icc 1 (1+8/diam (A : Set ℝ²))) ∧
      n < 19*ts.length :=
  optimizer_many_near_unit_triangles hcard hA hmin (diameter_ge_160_of_card hn hcard hA)

#print axioms diameter_ge_160_of_card
#print axioms optimizer_many_near_unit_triangles_of_card

end W57.NearUnitTriangles

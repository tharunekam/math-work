import C4DegreeNormalization
import C4StarPadding

/-! The high-degree hypothesis of the triangle-free R2 branch can be
enforced by star padding. The original power-saving exponent is preserved. -/

namespace Erdos159DegreeNormalization

open Finset SimpleGraph
open scoped Classical

private theorem padded_power_le (n : ℕ) (hn : 1 ≤ n) (p : ℝ) :
    (((2*n+1 : ℕ) : ℝ) ^ p) ≤ max 1 ((3 : ℝ)^p) * (n : ℝ)^p := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnn : (0 : ℝ) ≤ n := hnp.le
  have hsmall : (n : ℝ) ≤ ((2*n+1 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 2*n+1 by omega)
  have hbig : ((2*n+1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
    exact_mod_cast (show 2*n+1 ≤ 3*n by omega)
  by_cases hp : 0 ≤ p
  · calc
      _ ≤ (3 * (n : ℝ))^p :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hbig hp
      _ = (3 : ℝ)^p * (n : ℝ)^p := Real.mul_rpow (by norm_num) hnn
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hnn p)
  · calc
      _ ≤ (n : ℝ)^p := Real.rpow_le_rpow_of_nonpos hnp hsmall (le_of_not_ge hp)
      _ = (1 : ℝ) * (n : ℝ)^p := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hnn p)

/-- A high-degree bound with fixed ε and A supplies the same exponent for every graph. -/
theorem padded_order_bound {ε A : ℝ} (hA : 1 ≤ A)
    (hhigh : ∀ (n m : ℕ) (G : SimpleGraph (Fin m)), 1 ≤ n →
      ¬ (cycleGraph 4).IsContained G → G.CliqueFree 3 →
      ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∃ v : Fin m, n < 2 * (Finset.univ.filter (G.Adj v)).card) →
      (m : ℝ) ≤ A * (n : ℝ) ^ (2 - ε))
    {n m : ℕ} (G : SimpleGraph (Fin m)) (hn : 1 ≤ n)
    (h4 : ¬ (cycleGraph 4).IsContained G) (h3 : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) :
    (m : ℝ) ≤ (A * max 1 ((3 : ℝ) ^ (2 - ε))) * (n : ℝ) ^ (2 - ε) := by
  obtain ⟨M, hm, H, hc, ht, hi', hd⟩ :=
    Erdos159StarPadding.exists_high_degree_padding n m G hn h4 h3 hi
  have hb := hhigh (2*n+1) M H (by omega) hc ht hi' hd
  calc
    (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    _ ≤ A * ((2*n+1 : ℕ) : ℝ) ^ (2 - ε) := hb
    _ ≤ A * (max 1 ((3 : ℝ)^(2-ε)) * (n : ℝ)^(2-ε)) :=
      mul_le_mul_of_nonneg_left (padded_power_le n hn (2-ε)) (by linarith)
    _ = _ := (mul_assoc _ _ _).symm

theorem uniform_of_high_degree (h : H2) : UniformBound := by
  obtain ⟨ε,A,hε,hA,hhigh⟩ := h
  let K := max 1 ((3 : ℝ)^(2-ε))
  have hK : 1 ≤ K := le_max_left _ _
  have hAK : 1 ≤ A*K := by
    calc
      (1 : ℝ) ≤ A := hA
      _ = A*1 := (mul_one _).symm
      _ ≤ A*K := mul_le_mul_of_nonneg_left hK (by linarith)
  exact ⟨ε,A*K,hε,hAK,fun n m G hn h4 h3 hi => padded_order_bound hA hhigh G hn h4 h3 hi⟩

theorem low_degree_of_high_degree (h : H2) : H1 := by
  obtain ⟨ε,A,hε,hA,hb⟩ := uniform_of_high_degree h
  exact ⟨ε,A,hε,hA,fun n m G hn h4 h3 hi _ => hb n m G hn h4 h3 hi⟩

theorem low_degree_iff_high_degree : H1 ↔ H2 :=
  ⟨high_degree_of_low_degree,low_degree_of_high_degree⟩

end Erdos159DegreeNormalization

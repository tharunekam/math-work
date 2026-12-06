import IntersectionCounts
import Mathlib

/-! Uniform bounds for the reciprocal Euler product and its omitted subset weights. -/

namespace Fleet687.Bonferroni

open Finset Nat

/-- Moving the cutoff across a single prime bounds the reciprocal Euler product
from below and a two-weight product from above, with absolute constants. -/
theorem two_euler_products (x : ℕ) (hx : 1 ≤ x) :
    1 / (x : ℝ) ≤ ∏ p ∈ primesLE x, (1 - (p : ℝ)⁻¹) ∧
    (∏ p ∈ primesLE x, (1 + 2 / (p : ℝ))) ≤ (x : ℝ)^2 := by
  induction x, hx using Nat.le_induction with
  | base =>
    have empty : primesLE 1 = ∅ := by decide
    norm_num [empty]
  | succ x hx ih =>
    have xp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have sp : 0 < (x : ℝ) + 1 := by positivity
    have outside : x+1 ∉ primesLE x := fun hp => by
      have h := (mem_primesLE.mp hp).1
      omega
    rw [primesLE_succ]
    split_ifs with prime
    · rw [prod_insert outside, prod_insert outside]
      push_cast
      constructor
      · have factor : 0 ≤ 1 - ((x : ℝ) + 1)⁻¹ := by
          have h := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
            (show (1 : ℝ) ≤ (x : ℝ)+1 by linarith))
          simpa only [one_div, inv_one, sub_nonneg] using h
        calc
          1 / ((x : ℝ)+1) = (1 - ((x : ℝ)+1)⁻¹) * (1 / (x : ℝ)) := by
            field_simp
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ih.1 factor
      · calc
          _ ≤ (1 + 2 / ((x : ℝ)+1)) * (x : ℝ)^2 :=
            mul_le_mul_of_nonneg_left ih.2 (by positivity)
          _ ≤ _ := by
            have ratio : 1 + 2 / ((x : ℝ)+1) = ((x : ℝ)+3) / ((x : ℝ)+1) := by
              apply (eq_div_iff sp.ne').mpr
              field_simp
              ring
            rw [ratio, div_mul_eq_mul_div]
            apply (div_le_iff₀ sp).mpr
            nlinarith
    · push_cast
      exact ⟨(one_div_le_one_div_of_le xp (by linarith)).trans ih.1, ih.2.trans (by nlinarith)⟩

noncomputable def subsetWeight (T : Finset ℕ) : ℝ := ∏ p ∈ T, (p : ℝ)⁻¹

private theorem weight_nonneg (T : Finset ℕ) : 0 ≤ subsetWeight T :=
  Finset.prod_nonneg fun _ _ => by positivity

/-- Past order d, all reciprocal-product weights have total at most x² / 2^(d+1). -/
theorem omitted_mass (x d : ℕ) (hx : 1 ≤ x) :
    (2 : ℝ)^(d+1) * (∑ T ∈ (primesLE x).powerset.filter (fun T => d < T.card), subsetWeight T)
      ≤ (x : ℝ)^2 := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ T ∈ (primesLE x).powerset.filter (fun T => d < T.card), ∏ p ∈ T, (2 : ℝ) / p := by
      apply sum_le_sum
      intro T hT
      have product : (∏ p ∈ T, (2 : ℝ) / p) = (2 : ℝ)^T.card * subsetWeight T := by
        simp [div_eq_mul_inv, prod_mul_distrib, subsetWeight]
      rw [product]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (mem_filter.mp hT).2) (weight_nonneg T)
    _ ≤ ∑ T ∈ (primesLE x).powerset, ∏ p ∈ T, (2 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => prod_nonneg fun _ _ => by positivity
    _ = ∏ p ∈ primesLE x, (1 + 2 / (p : ℝ)) := (Finset.prod_one_add (f := fun p : ℕ => (2 : ℝ) / p) _).symm
    _ ≤ _ := (two_euler_products x hx).2

/-- The full signed prime-subset sum is the ordinary reciprocal Euler product. -/
theorem signed_subset_sum (P : Finset ℕ) :
    (∑ T ∈ P.powerset, (-1 : ℝ)^T.card * subsetWeight T) =
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
  have term (T : Finset ℕ) :
      (∏ p ∈ T, -(p : ℝ)⁻¹) = (-1 : ℝ)^T.card * subsetWeight T := by
    calc
      _ = ∏ p ∈ T, (-1 : ℝ) * (p : ℝ)⁻¹ := by simp
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, subsetWeight]
  simp_rw [← term]
  simpa only [sub_eq_add_neg] using (Finset.prod_one_add (f := fun p : ℕ => -(p : ℝ)⁻¹) P).symm

/-- The signed sum up through order d differs from the full product by at
most the entire positive omitted mass, irrespective of the parity of d. -/
theorem lower_truncated_density (x d : ℕ) (hx : 1 ≤ x) :
    1 / (x : ℝ) - (x : ℝ)^2 / (2 : ℝ)^(d+1) ≤
      ∑ T ∈ (primesLE x).powerset.filter (fun T => T.card ≤ d),
        (-1 : ℝ)^T.card * subsetWeight T := by
  classical
  let P := (primesLE x).powerset
  let small := P.filter (fun T => T.card ≤ d)
  let large := P.filter (fun T => d < T.card)
  let w (T : Finset ℕ) := (-1 : ℝ)^T.card * subsetWeight T
  have all_mass : (∑ T ∈ small, w T) + (∑ T ∈ large, w T) =
      ∏ p ∈ primesLE x, (1 - (p : ℝ)⁻¹) := by
    calc
      _ = ∑ T ∈ P, w T := by
        simpa only [small, large, not_le] using
          (Finset.sum_filter_add_sum_filter_not P (fun T : Finset ℕ => T.card ≤ d) w)
      _ = _ := signed_subset_sum (primesLE x)
  have bound : (∑ T ∈ large, w T) ≤ ∑ T ∈ large, subsetWeight T := by
    apply sum_le_sum
    intro T _hT
    have sign : (-1 : ℝ)^T.card ≤ 1 := by
      calc
        _ ≤ |(-1 : ℝ)^T.card| := le_abs_self _
        _ = 1 := by simp
    simpa only [w, one_mul] using mul_le_mul_of_nonneg_right sign (weight_nonneg T)
  have tail : (∑ T ∈ large, subsetWeight T) ≤ (x : ℝ)^2 / (2 : ℝ)^(d+1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [large, P, mul_comm] using omitted_mass x d hx
  have main := (two_euler_products x hx).1
  change 1 / (x : ℝ) - (x : ℝ)^2 / (2 : ℝ)^(d+1) ≤ ∑ T ∈ small, w T
  linarith

/-- A logarithmic number of intersections retains at least half the basic
Euler-product lower bound when the order satisfies a pure integer inequality. -/
theorem half_density {x d : ℕ} (hx : 1 ≤ x) (size : 2*x^3 ≤ 2^(d+1)) :
    1 / (2*(x : ℝ)) ≤ ∑ T ∈ (primesLE x).powerset.filter (fun T => T.card ≤ d),
      (-1 : ℝ)^T.card * subsetWeight T := by
  have xp : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have tail : (x : ℝ)^2 / (2 : ℝ)^(d+1) ≤ 1 / (2*(x : ℝ)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h : 2 * (x : ℝ)^3 ≤ (2 : ℝ)^(d+1) := by exact_mod_cast size
    nlinarith
  have split : 1 / (x : ℝ) = 1 / (2*(x : ℝ)) + 1 / (2*(x : ℝ)) := by
    field_simp [xp.ne']
    ring
  have lower := lower_truncated_density x d hx
  linarith

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.two_euler_products
#print axioms Fleet687.Bonferroni.omitted_mass
#print axioms Fleet687.Bonferroni.signed_subset_sum

#print axioms Fleet687.Bonferroni.lower_truncated_density
#print axioms Fleet687.Bonferroni.half_density

import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Disjoint active blocks of the original complete cyclic grid occupy
at most its original prime volume, even when the last partial block is
discarded. -/
theorem original_active_grid_volume {p K : ℕ} (J : Finset (Fin (p/K))) :
    K*J.card≤p := calc
  _ ≤ K*(p/K) := Nat.mul_le_mul_left _ (by simpa only [Fintype.card_fin] using Finset.card_le_univ J)
  _ ≤ p := Nat.mul_div_le p K

/-- Sum the actual terminal absolute correlations over the two levels of
genuine physical blocks. The same estimate also bounds the total prime
volume of those terminal parents, which controls the number of signed
pieces in the following rectification. -/
theorem nested_original_window_correlation_mass {I : Type*} {H : I → Type*}
    (J : Finset I) (U : (i : I) → Finset (H i)) (p p₁ K : ℕ) (L p₂ : I → ℕ)
    {β β' η : ℝ} (bp : 0≤β') (ep : 0≤η) (W : (i : I) → H i → ℝ)
    (root : (β/(4:ℝ)^3)*(p:ℝ)≤4*(2:ℝ)^4*(K:ℝ)*(J.card:ℝ))
    (first : K≤p₁) (firstCap : p₁≤4*K) (firstFit : K*J.card≤p)
    (children : ∀ i ∈ J, (β'/(4:ℝ)^2)*(p₁:ℝ)≤4*(2:ℝ)^3*(L i:ℝ)*((U i).card:ℝ))
    (next : ∀ i ∈ J, L i≤p₂ i) (nextCap : ∀ i ∈ J, p₂ i≤4*L i)
    (nextFit : ∀ i ∈ J, L i*(U i).card≤p₁)
    (terminal : ∀ i ∈ J, ∀ j ∈ U i, (p₂ i:ℝ)*η/2≤W i j) :
    (β*β'*η/(2:ℝ)^22)*(p:ℝ)≤∑ i ∈ J, ∑ j ∈ U i, W i j ∧
      (∑ _i ∈ J, p₁)≤4*p ∧ (∑ i ∈ J, ∑ _j ∈ U i, p₂ i)≤16*p := by
  classical
  have firstMass : (β/4096)*(p:ℝ)≤∑ _i ∈ J, (p₁:ℝ) := calc
    _ ≤ (J.card:ℝ)*(K:ℝ) := by nlinarith only [root]
    _ ≤ (J.card:ℝ)*(p₁:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast first) (by positivity)
    _ = _ := by simp
  have childMass (i) (hi : i ∈ J) : (β'/512)*(p₁:ℝ)≤∑ _j ∈ U i, (p₂ i:ℝ) := calc
    _ ≤ ((U i).card:ℝ)*(L i:ℝ) := by nlinarith only [children i hi]
    _ ≤ ((U i).card:ℝ)*(p₂ i:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast next i hi) (by positivity)
    _ = _ := by simp
  have parents : (β'/512)*((β/4096)*(p:ℝ))≤∑ i ∈ J, ∑ _j ∈ U i, (p₂ i:ℝ) := calc
    _ ≤ (β'/512)*(∑ _i ∈ J, (p₁:ℝ)) := mul_le_mul_of_nonneg_left firstMass (by positivity)
    _ = ∑ _i ∈ J, (β'/512)*(p₁:ℝ) := Finset.mul_sum _ _ _
    _ ≤ _ := sum_le_sum childMass
  have corr : (η/2)*(∑ i ∈ J, ∑ _j ∈ U i, (p₂ i:ℝ))≤∑ i ∈ J, ∑ j ∈ U i, W i j := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    calc
      _ = (p₂ i:ℝ)*η/2 := by ring
      _ ≤ _ := terminal i hi j hj
  have cap₁ : (∑ _i ∈ J, p₁)≤4*p := calc
    _ ≤ ∑ _i ∈ J, 4*K := sum_le_sum (fun _ _ => firstCap)
    _ = 4*(K*J.card) := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ firstFit
  have small (i) (hi : i ∈ J) : (∑ _j ∈ U i,p₂ i)≤4*p₁ := calc
    _ ≤ ∑ _j ∈ U i,4*L i := sum_le_sum (fun _ _ => nextCap i hi)
    _ = 4*(L i*(U i).card) := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (nextFit i hi)
  refine ⟨?_,cap₁,?_⟩
  · calc
      _ = (η/2)*((β'/512)*((β/4096)*(p:ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left parents (by positivity)).trans corr
  · calc
      _ ≤ ∑ _i ∈ J, 4*p₁ := sum_le_sum small
      _ = 4*(∑ _i ∈ J, p₁) := (Finset.mul_sum _ _ _).symm
      _ ≤ 4*(4*p) := Nat.mul_le_mul_left 4 cap₁
      _ = _ := by ring

end E138Regularity.Higher

import OriginalWeightedNeighborhood

open scoped BigOperators Pointwise
open Finset

namespace E138Regularity.OriginalWeightedNeighborhood

variable {K : Type*} [Fintype K] [AddCommGroup K]

/-- Reindex in the total sum of the physical and output coordinates. All counting
occurs in the true pair-sum histogram, with physical normalization p. -/
theorem interaction_eq_sum_pair_squares {p : ℝ} (pp : p ≠ 0) (μ : K → ℝ) :
    p*interaction μ μ (normalizedPairSums p μ) =
      ∑ s : K, (∑ i : K, μ i*μ (s-i))^2 := by
  classical
  let R := normalizedPairSums p μ
  have changeSum (i : K) : (∑ x : K, μ i*μ x*R (i+x)) =
      ∑ s : K, μ i*μ (s-i)*R s := by
    apply Fintype.sum_equiv (Equiv.addLeft i)
    intro x
    change _ = μ i*μ (i+x-i)*R (i+x)
    rw [show i+x-i=x by abel]
  have unfolded : interaction μ μ R = ∑ s : K, (∑ i : K, μ i*μ (s-i))*R s := by
    unfold interaction
    simp_rw [changeSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_mul]
  rw [show normalizedPairSums p μ=R by rfl,unfolded,mul_sum]
  apply sum_congr rfl
  intro s _
  dsimp only [R,normalizedPairSums]
  field_simp [pp]

omit [Fintype K] in
theorem card_pair_representation [DecidableEq K] (B : Finset K) (s : K) :
    ((B ×ˢ B).filter fun u => u.1+u.2=s).card =
      (B.filter fun x => s-x ∈ B).card := by
  classical
  let f (x : K) := (x,s-x)
  have eq : (B ×ˢ B).filter (fun u => u.1+u.2=s) = (B.filter fun x => s-x ∈ B).image f := by
    ext u
    constructor
    · intro hu
      obtain ⟨points,hs⟩ := mem_filter.mp hu
      obtain ⟨hl,hr⟩ := mem_product.mp points
      have right : s-u.1=u.2 := by rw [← hs]; abel
      exact mem_image.mpr ⟨u.1,mem_filter.mpr ⟨hl,right.symm ▸ hr⟩,Prod.ext rfl right⟩
    · intro hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      obtain ⟨hx,hy⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by dsimp only [f]; abel⟩
  rw [eq,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

/-- A single true subset with atom mass at least η transfers its entire
standard additive energy to the original weighted interaction. -/
theorem heavy_subset_supplies_weighted_energy [DecidableEq K] {p η : ℝ}
    (pp : 0 < p) (hp : 0 ≤ η) (μ : K → ℝ) (np : ∀ i, 0 ≤ μ i)
    (B : Finset K) (heavy : ∀ i ∈ B, η ≤ μ i) :
    η^4*(B.addEnergy B:ℝ) ≤ p*interaction μ μ (normalizedPairSums p μ) := by
  classical
  have lower (s : K) : η^2*((B.filter fun x => s-x∈B).card:ℝ) ≤ ∑ i : K, μ i*μ (s-i) := by
    let D := B.filter fun x => s-x∈B
    calc
      _ = ∑ _x ∈ D, η^2 := by simp [D,mul_comm]
      _ ≤ ∑ x ∈ D, μ x*μ (s-x) := by
        apply sum_le_sum
        intro x hx
        rw [pow_two]
        exact mul_le_mul (heavy x (mem_filter.mp hx).1) (heavy _ (mem_filter.mp hx).2) hp (np x)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (np x) (np _))
  rw [interaction_eq_sum_pair_squares pp.ne',addEnergy_eq_sum_sq,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro s _
  rw [Nat.cast_pow,card_pair_representation]
  calc
    _ = (η^2*((B.filter fun x => s-x∈B).card:ℝ))^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (lower s) 2

end E138Regularity.OriginalWeightedNeighborhood

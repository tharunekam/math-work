
namespace Fleet661

/-- Exact square expansion for two residue occupancy vectors. -/
theorem collision_occupancy_square_identity {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) :
    (∑ i ∈ s, (a i - b i)^2) =
      (∑ i ∈ s, (a i)^2) + (∑ i ∈ s, (b i)^2) -
        2 * (∑ i ∈ s, a i * b i) := by
  calc
    _ = ∑ i ∈ s, ((a i)^2 + (b i)^2 - 2 * (a i * b i)) :=
      Finset.sum_congr rfl (fun i _ => by ring)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Each local cross collision can be clipped above a baseline before summing
the budget. The hypotheses are the separate internal occupancy lower bounds. -/
theorem collision_occupancy_clipped_bound {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (c : ℝ)
    (ha : c ≤ ∑ i ∈ s, (a i)^2) (hb : c ≤ ∑ i ∈ s, (b i)^2) :
    2 * max 0 ((∑ i ∈ s, a i * b i) - c) ≤
      (∑ i ∈ s, (a i)^2) + (∑ i ∈ s, (b i)^2) - 2*c := by
  have hnon : 0 ≤ ∑ i ∈ s, (a i - b i)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i - b i))
  rw [collision_occupancy_square_identity] at hnon
  by_cases h : 0 ≤ (∑ i ∈ s, a i * b i) - c
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left (le_of_not_ge h)]
    linarith

/-- The clipped excess bound sums over any weighted family of partitions. -/
theorem weighted_collision_occupancy_clipped_bound {ι κ : Type*}
    (P : Finset κ) (s : κ → Finset ι) (a b : κ → ι → ℝ) (c w : κ → ℝ)
    (ha : ∀ j ∈ P, c j ≤ ∑ i ∈ s j, (a j i)^2)
    (hb : ∀ j ∈ P, c j ≤ ∑ i ∈ s j, (b j i)^2)
    (hw : ∀ j ∈ P, 0 ≤ w j) :
    (∑ j ∈ P, w j * (2 * max 0 ((∑ i ∈ s j, a j i * b j i) - c j))) ≤
      ∑ j ∈ P, w j * ((∑ i ∈ s j, (a j i)^2) +
        (∑ i ∈ s j, (b j i)^2) - 2*c j) := by
  exact Finset.sum_le_sum (fun j hj =>
    mul_le_mul_of_nonneg_left
      (collision_occupancy_clipped_bound (s j) (a j) (b j) (c j)
        (ha j hj) (hb j hj)) (hw j hj))

/-- Two antipodal masks found in the exact radius-28 two-block search. -/
def twoHitSixA : Finset (ℤ × ℤ) :=
  {(1,-11), (0,12), (23,13), (-22,-12), (24,-10), (-23,11)}

def twoHitSixB : Finset (ℤ × ℤ) :=
  {(11,24), (-10,-23), (12,1), (-11,0), (13,-22), (-12,23)}

theorem twoHitSix_certificate :
    twoHitSixA.card = 6 ∧ twoHitSixB.card = 6 ∧
    Disjoint twoHitSixA twoHitSixB ∧
    integerCrossPalette twoHitSixA twoHitSixB = {265,1325,2385} := by
  decide

theorem twoHitSix_actual_count :
    (Erdos661.crossDistanceSet (twoHitSixA.image integerPlanePoint)
      (twoHitSixB.image integerPlanePoint)).card = 3 := by
  rw [integer_crossDistanceSet_card, twoHitSix_certificate.2.2.2]
  decide

theorem minimalCrossDistances_6_le_3 :
    Erdos661.minimalCrossDistances (EuclideanSpace ℝ (Fin 2)) 6 ≤ 3 := by
  obtain ⟨ha,hb,hab,hs⟩ := twoHitSix_certificate
  have h := minimalCrossDistances_le_integerCrossPalette 6 twoHitSixA twoHitSixB
    ha.ge hb.ge hab
  rw [hs] at h
  exact h.trans (by decide)

end Fleet661

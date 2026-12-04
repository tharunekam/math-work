/-!
Euclidean realization of the radical-column palette.
Append after the columnSquaredDistances counting development.
This candidate has not yet been compiled.
-/

namespace Fleet661

noncomputable def radicalColumn (h : ℕ) (x : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 h).image (fun j =>
    (WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)] :
      EuclideanSpace ℝ (Fin 2)))

noncomputable def shiftedRadicalColumn (h : ℕ) (x u v : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (Finset.Icc 1 h).image (fun k =>
    (WithLp.toLp 2 ![x + u, Real.sqrt (k : ℝ) + v] :
      EuclideanSpace ℝ (Fin 2)))

lemma radicalColumn_point_dist_sq (x u v : ℝ) (j k : ℕ) :
    dist (WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)] :
        EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![x + u, Real.sqrt (k : ℝ) + v]) ^ 2 =
      u ^ 2 + (Real.sqrt (j : ℝ) - Real.sqrt (k : ℝ) - v) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  change dist x (x + u) ^ 2 +
      dist (Real.sqrt (j : ℝ)) (Real.sqrt (k : ℝ) + v) ^ 2 =
    u ^ 2 + (Real.sqrt (j : ℝ) - Real.sqrt (k : ℝ) - v) ^ 2
  simp only [Real.dist_eq, sq_abs]
  ring

lemma columnSquaredDistances_subset_sq_image_crossDistanceSet
    (h : ℕ) (x u v : ℝ) :
    columnSquaredDistances h u v ⊆
      (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).image (fun d : ℝ => d ^ 2) := by
  classical
  intro z hz
  obtain ⟨⟨j, k⟩, hjk, hvalue⟩ := Finset.mem_image.mp hz
  obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
  let P : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x, Real.sqrt (j : ℝ)]
  let Q : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![x + u, Real.sqrt (k : ℝ) + v]
  have hP : P ∈ radicalColumn h x :=
    Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have hQ : Q ∈ shiftedRadicalColumn h x u v :=
    Finset.mem_image.mpr ⟨k, hk, rfl⟩
  have hdist : dist P Q ∈
      Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v) :=
    Finset.mem_image.mpr
      ⟨(P, Q), Finset.mem_product.mpr ⟨hP, hQ⟩, rfl⟩
  exact Finset.mem_image.mpr
    ⟨dist P Q, hdist, (radicalColumn_point_dist_sq x u v j k).trans hvalue⟩

lemma columnSquaredDistances_card_le_crossDistanceSet
    (h : ℕ) (x u v : ℝ) :
    (columnSquaredDistances h u v).card ≤
      (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).card := by
  classical
  exact (Finset.card_le_card
    (columnSquaredDistances_subset_sq_image_crossDistanceSet h x u v)).trans
    Finset.card_image_le

/-- Exact square-root lower bound for actual Euclidean cross distances
between a radical column and any of its real translates. -/
theorem radicalColumn_crossDistanceSet_card_lower
    (h : ℕ) (x u v : ℝ) :
    h * (h - Nat.sqrt h) ≤
      2 * (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).card :=
  (columnSquaredDistances_card_lower h u v).trans
    (Nat.mul_le_mul_left 2
      (columnSquaredDistances_card_le_crossDistanceSet h x u v))

/-- Every translated radical column of height at least four
determines at least one quarter of the height squared in cross distances. -/
theorem nat_sq_le_four_mul_radicalColumn_crossDistanceSet_card
    (h : ℕ) (hh : 4 ≤ h) (x u v : ℝ) :
    h ^ 2 ≤
      4 * (Erdos661.crossDistanceSet (radicalColumn h x)
        (shiftedRadicalColumn h x u v)).card :=
  (nat_sq_le_four_mul_columnSquaredDistances_card h hh u v).trans
    (Nat.mul_le_mul_left 4
      (columnSquaredDistances_card_le_crossDistanceSet h x u v))

end Fleet661

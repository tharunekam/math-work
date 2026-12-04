import Mathlib

open scoped BigOperators

namespace MathFleetC5Deletion

universe u
variable {V : Type u}

/-- The five-cycle adjacency convention used throughout the deletion collar. -/
def cycleAdj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1
instance : DecidableRel cycleAdj := fun i j => by unfold cycleAdj; infer_instance

theorem cycleAdj_symm (i j : Fin 5) : cycleAdj i j ↔ cycleAdj j i := by
  simp only [cycleAdj, or_comm]

/-- Two types that are not adjacent have a common legal neighbor type. -/
theorem common_cycle_neighbor :
    ∀ i j : Fin 5, ¬ cycleAdj i j →
      ∃ k : Fin 5, cycleAdj i k ∧ cycleAdj j k := by
  decide

/-- A finite weighted charging bound.  No symmetry assumption is needed:
we bound the two endpoint charges by the full square of the vertex set. -/
theorem finite_charge_bound
    (s : Finset V) (w l : V → ℝ) (K : V → V → Prop)
    [DecidableRel K] (c : ℝ)
    (hw : ∀ v ∈ s, 0 ≤ w v)
    (hl : ∀ v ∈ s, 0 ≤ l v)
    (hcharge : ∀ u ∈ s, ∀ v ∈ s, K u v → c ≤ l u + l v) :
    c * (∑ u ∈ s, ∑ v ∈ s, if K u v then w u * w v else 0) ≤
      2 * (∑ u ∈ s, w u) * (∑ u ∈ s, w u * l u) := by
  have hp (u : V) (hu : u ∈ s) (v : V) (hv : v ∈ s) :
      c * (if K u v then w u * w v else 0) ≤
        w u * w v * (l u + l v) := by
    by_cases h : K u v
    · simp only [h, if_true]
      calc
        c * (w u * w v) ≤ (l u + l v) * (w u * w v) :=
          mul_le_mul_of_nonneg_right (hcharge u hu v hv h)
            (mul_nonneg (hw u hu) (hw v hv))
        _ = w u * w v * (l u + l v) := by ring
    · simp only [h, if_false, mul_zero]
      exact mul_nonneg (mul_nonneg (hw u hu) (hw v hv))
        (add_nonneg (hl u hu) (hl v hv))
  calc
    c * (∑ u ∈ s, ∑ v ∈ s, if K u v then w u * w v else 0) =
        ∑ u ∈ s, ∑ v ∈ s, c * (if K u v then w u * w v else 0) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ u ∈ s, ∑ v ∈ s, w u * w v * (l u + l v) := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.sum_le_sum (fun v hv => hp u hu v hv)
    _ = (∑ u ∈ s, w u * l u) * (∑ v ∈ s, w v) +
        (∑ u ∈ s, w u) * (∑ v ∈ s, w v * l v) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = 2 * (∑ u ∈ s, w u) * (∑ u ∈ s, w u * l u) := by ring

section GoodClasses

variable [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (G : Finset V) (w : V → ℝ)

/-- Mass of one original good class. -/
def goodClassMass (j : Fin 5) : ℝ :=
  ∑ z ∈ G, if g z = j then w z else 0

/-- Missing legal adjacency from a vertex into the original good set. -/
def missingGood (u : V) : ℝ :=
  ∑ z ∈ G, if cycleAdj (g u) (g z) ∧ ¬ R u z then w z else 0

theorem missingGood_nonneg
    (hw : ∀ z ∈ G, 0 ≤ w z) (u : V) :
    0 ≤ missingGood R g G w u := by
  unfold missingGood
  apply Finset.sum_nonneg
  intro z hz
  split_ifs <;> simp_all

/-- If two vertices have disjoint neighborhoods in a shared legal good class,
their combined missing legal adjacency pays for the whole class. -/
theorem shared_class_charge
    (hw : ∀ z ∈ G, 0 ≤ w z)
    (u v : V) (j : Fin 5)
    (hu : cycleAdj (g u) j) (hv : cycleAdj (g v) j)
    (hdisj : ∀ z ∈ G, ¬ (R u z ∧ R v z)) :
    goodClassMass g G w j ≤ missingGood R g G w u + missingGood R g G w v := by
  unfold goodClassMass missingGood
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  by_cases hj : g z = j
  · have hzu : cycleAdj (g u) (g z) := by simpa [hj] using hu
    have hzv : cycleAdj (g v) (g z) := by simpa [hj] using hv
    by_cases hru : R u z
    · have hrv : ¬ R v z := fun h => hdisj z hz ⟨hru, h⟩
      simp [hj, hzu, hzv, hru, hrv]
    · by_cases hrv : R v z
      · simp [hj, hzu, hzv, hru, hrv]
      · have h : w z ≤ w z + w z := by linarith [hw z hz]
        simpa [hj, hzu, hzv, hru, hrv] using h
  · simp only [hj, if_false]
    apply add_nonneg
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- Triangle-freeness supplies the disjoint-neighborhood premise. -/
theorem illegal_pair_charge
    (hw : ∀ z ∈ G, 0 ≤ w z) (c : ℝ)
    (hy : ∀ j : Fin 5, c ≤ goodClassMass g G w j)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (u v : V) (hR : R u v) (hbad : ¬ cycleAdj (g u) (g v)) :
    c ≤ missingGood R g G w u + missingGood R g G w v := by
  obtain ⟨j, hu, hv⟩ := common_cycle_neighbor (g u) (g v) hbad
  apply le_trans (hy j)
  apply shared_class_charge R g G w hw u v j hu hv
  intro z hz h
  exact htri u v z hR h.1 h.2

/-- Ordered illegal bad-bad mass is charged to unordered bad-good deficits. -/
theorem bad_bad_charge
    (B : Finset V) (hwB : ∀ u ∈ B, 0 ≤ w u) (hwG : ∀ z ∈ G, 0 ≤ w z)
    (c : ℝ) (hy : ∀ j : Fin 5, c ≤ goodClassMass g G w j)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False) :
    c * (∑ u ∈ B, ∑ v ∈ B,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
      2 * (∑ u ∈ B, w u) * (∑ u ∈ B, w u * missingGood R g G w u) := by
  apply finite_charge_bound B w (missingGood R g G w)
    (fun u v => R u v ∧ ¬ cycleAdj (g u) (g v)) c hwB
  · intro u hu
    exact missingGood_nonneg R g G w hwG u
  · intro u hu v hv h
    exact illegal_pair_charge R g G w hwG c hy htri u v h.1 h.2

end GoodClasses

/-- Once the full ordered missing mass D contains both orientations of the
bad-good deficit L, the charge becomes c I ≤ e D. -/
theorem charge_to_ordered_missing
    (I D e L c : ℝ) (he : 0 ≤ e)
    (hcharge : c * I ≤ 2 * e * L) (hmissing : 2 * L ≤ D) :
    c * I ≤ e * D := by
  have h := mul_le_mul_of_nonneg_left hmissing he
  nlinarith

/-- Constants for deleting at most 1/50 of the weight. -/
theorem charge_constant_one_fiftieth
    (I D e L : ℝ)
    (he : e ≤ (1 : ℝ) / 50) (hL : 0 ≤ L)
    (hcharge : ((9 : ℝ) / 50) * I ≤ 2 * e * L)
    (hmissing : 2 * L ≤ D) :
    I ≤ D / 9 := by
  have hsmall : 2 * e * L ≤ L / 25 := by nlinarith
  nlinarith

section WholeVertexSums

variable [Fintype V] [DecidableEq V]

/-- Restricting a symmetric nonnegative matrix to the two oriented parts of
a cut accounts for at most its total mass. -/
theorem twice_cut_le_total
    (F : V → V → ℝ) (bad : V → Prop) [DecidablePred bad]
    (hF : ∀ u v, 0 ≤ F u v) (hsym : ∀ u v, F u v = F v u) :
    2 * (∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0) ≤
      ∑ u : V, ∑ v : V, F u v := by
  have hswap :
      (∑ u : V, ∑ v : V, if ¬ bad u ∧ bad v then F u v else 0) =
      (∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    simp only [and_comm, hsym v u]
  have hpoint (u v : V) :
      (if bad u ∧ ¬ bad v then F u v else 0) +
      (if ¬ bad u ∧ bad v then F u v else 0) ≤ F u v := by
    by_cases hu : bad u <;> by_cases hv : bad v <;>
      simp [hu, hv, hF u v]
  have hsum :
      (∑ u : V, ∑ v : V,
        (if bad u ∧ ¬ bad v then F u v else 0) +
        (if ¬ bad u ∧ bad v then F u v else 0)) ≤
      ∑ u : V, ∑ v : V, F u v := by
    exact Finset.sum_le_sum (fun u hu =>
      Finset.sum_le_sum (fun v hv => hpoint u v))
  simp only [Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith

/-- Reindex a finite weighted sum by its five class fibers. -/
theorem sum_label_fiber (g : V → Fin 5) (f : V → ℝ) (H : Fin 5 → ℝ) :
    (∑ i : Fin 5, H i * (∑ u : V, if g u = i then f u else 0)) =
      ∑ u : V, H (g u) * f u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_ite, mul_zero]
  simp

/-- Double fiber reindexing for an arbitrary pair coefficient. -/
theorem sum_label_pair
    (g : V → Fin 5) (f : V → V → ℝ) (H : Fin 5 → Fin 5 → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, H i j *
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
      ∑ u : V, ∑ v : V, H (g u) (g v) * f u v := by
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin 5, ∑ i : Fin 5, H i j *
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
        ∑ j : Fin 5, ∑ u : V, H (g u) j *
          (∑ v : V, if g v = j then f u v else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact sum_label_fiber g
        (fun u => ∑ v : V, if g v = j then f u v else 0)
        (fun i => H i j)
    _ = ∑ u : V, ∑ j : Fin 5, H (g u) j *
          (∑ v : V, if g v = j then f u v else 0) := Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, H (g u) (g v) * f u v := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_label_fiber g (f u) (H (g u))

end WholeVertexSums

end MathFleetC5Deletion

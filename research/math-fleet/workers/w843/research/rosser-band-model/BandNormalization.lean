import RelativeDensity

namespace Fleet687.Rosser

variable {ι : Type*}

private theorem prefix_nonneg (v : ι → ℝ) (nonneg : ∀ p, 0 ≤ v p) (chosen : List ι) :
    0 ≤ prefixProduct v chosen := by
  induction chosen with
  | nil => simp [prefixProduct]
  | cons p rest ih => exact mul_nonneg (nonneg p) ih

/-- Normalize one first-discard contribution at the actual last prime of its
band, then bound that partial band's reciprocal density by its total mass.
All higher bands have already been completely processed. -/
theorem normalize_at_band (v : ι → ℝ) (positive : ∀ p, 0 ≤ v p ∧ v p < 1)
    (chosen higher front unused later : List ι) {S : ℝ}
    (mass : weightSum v (front++unused) ≤ S) (small : S<1) :
    prefixProduct v chosen * remaining v (unused++later) /
      remaining v ((higher++front)++(unused++later)) ≤
        (prefixProduct v chosen / remaining v higher) * (1/(1-S)) := by
  rw [normalize_cut v (fun p => (positive p).2),remaining_append]
  have scalar := prefix_inverse_bound v (fun p => ⟨(positive p).1,(positive p).2.le⟩)
    front unused mass small
  have weight : 0 ≤ prefixProduct v chosen / remaining v higher :=
    div_nonneg (prefix_nonneg v (fun p => (positive p).1) chosen)
      (remaining_positive v (fun p => (positive p).2) higher).le
  calc
    _ = (prefixProduct v chosen / remaining v higher) * (1/remaining v front) := by
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left scalar weight

private theorem sum_cut_bounds (v : ι → ℝ) (q : ℝ) (f : Cut ι → ℝ)
    (xs : List (Cut ι))
    (bounded : ∀ t ∈ xs, prefixProduct v t.1 * remaining v t.2 / q ≤ f t) :
    cutMass v xs / q ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp [cutMass]
  | cons t ts ih =>
    have head := bounded t (by simp)
    have tail := ih (fun z hz => bounded z (List.mem_cons_of_mem _ hz))
    simpa only [cutMass, add_div, List.map_cons, List.sum_cons] using add_le_add head tail

/-- Per-cut upper bounds sum to an upper bound on the true normalized Rosser error. -/
theorem normalized_boundary_le (stop : Bool) (gate : Gate) (charge : ι → ℕ)
    (v : ι → ℝ) (ps : List ι) (parity : Bool) (cost : ℕ) (f : Cut ι → ℝ)
    (bounded : ∀ t ∈ cuts stop gate charge ps parity cost,
      prefixProduct v t.1 * remaining v t.2 / remaining v ps ≤ f t) :
    boundary stop gate charge v ps parity cost / remaining v ps ≤
      ((cuts stop gate charge ps parity cost).map f).sum := by
  rw [boundary_eq_cuts]
  exact sum_cut_bounds v (remaining v ps) f _ bounded

end Fleet687.Rosser

#print axioms Fleet687.Rosser.normalize_at_band
#print axioms Fleet687.Rosser.normalized_boundary_le

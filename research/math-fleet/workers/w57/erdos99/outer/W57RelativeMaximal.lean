import W57ActiveConnectivity

open scoped Classical

namespace W57.ActiveConnectivity

variable {ι : Type*} [Fintype ι]

/-- The labeled placement contains no three pairwise unit-separated points. -/
def NoUnitTriangle (P : ι → ℂ) : Prop :=
  ∀ i j k, dist (P i) (P j) = 1 → dist (P j) (P k) = 1 → dist (P i) (P k) ≠ 1

/-- The orientation and length of each original unit edge survive. -/
def KeepsUnitVectors (P Q : ι → ℂ) : Prop :=
  ∀ i j, dist (P i) (P j) = 1 → Q j - Q i = P j - P i

theorem KeepsUnitVectors.unit_dist {P Q : ι → ℂ} (h : KeepsUnitVectors P Q)
    {i j : ι} (hij : dist (P i) (P j) = 1) : dist (Q i) (Q j) = 1 := by
  have hdist : dist (Q j) (Q i) = dist (P j) (P i) := by
    simpa only [dist_eq_norm] using congrArg norm (h i j hij)
  simpa only [dist_comm (Q j) (Q i), dist_comm (P j) (P i), hij] using hdist

theorem KeepsUnitVectors.trans {P Q T : ι → ℂ} (h : KeepsUnitVectors P Q)
    (h' : KeepsUnitVectors Q T) : KeepsUnitVectors P T :=
  fun i j hij => (h' i j (h.unit_dist hij)).trans (h i j hij)

/-- No feasible triangle-free placement preserving these vectors has more unit contacts. -/
def TriangleFreeMaximal (P : ι → ℂ) (D : ℝ) : Prop :=
  Feasible P D ∧ NoUnitTriangle P ∧ ∀ Q, Feasible Q D → NoUnitTriangle Q →
    KeepsUnitVectors P Q → (pairsAt Q 1).card ≤ (pairsAt P 1).card

/-- Any feasible triangle-free placement has a relatively maximal representative.
The new placement retains the displacement vector of every original unit edge. -/
theorem exists_triangleFreeMaximal {P : ι → ℂ} {D : ℝ} (hP : Feasible P D)
    (htri : NoUnitTriangle P) :
    ∃ Q, TriangleFreeMaximal Q D ∧ KeepsUnitVectors P Q := by
  classical
  let admissible (Q : ι → ℂ) := Feasible Q D ∧ NoUnitTriangle Q ∧ KeepsUnitVectors P Q
  let counts := (Finset.range (Fintype.card (ι × ι) + 1)).filter
    (fun n => ∃ Q, admissible Q ∧ (pairsAt Q 1).card = n)
  have hmem (Q : ι → ℂ) (hQ : admissible Q) : (pairsAt Q 1).card ∈ counts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),
      Q, hQ, rfl⟩
  have hne : counts.Nonempty := ⟨_, hmem P ⟨hP, htri, fun _ _ _ => rfl⟩⟩
  obtain ⟨Q, hQ, hcount⟩ := (Finset.mem_filter.mp (counts.max'_mem hne)).2
  refine ⟨Q, ⟨hQ.1, hQ.2.1, ?_⟩, hQ.2.2⟩
  intro T hT ht hv
  rw [hcount]
  exact counts.le_max' _ (hmem T ⟨hT, ht, hQ.2.2.trans hv⟩)

#print axioms exists_triangleFreeMaximal

end W57.ActiveConnectivity

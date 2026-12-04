import Mathlib.Data.Finset.Lattice.Fold

/-!
Exact realization criterion for prescribed maxima on finite sets of gaps.

The index family may be arbitrary. The application to a fixed cut chronology
uses intervals between successive marks of each decoration. This theorem
solves the height constraints for that fixed chronology; it does not choose
a legal chronology or synchronize an adaptive strategy.
-/

namespace W19HeightConstraints

universe u v

variable {I : Type u} {V : Type v}

def Eligible (sets : I → Finset V) (height : I → ℕ) (i : I) (x : V) : Prop :=
  x ∈ sets i ∧ ∀ j, x ∈ sets j → height i ≤ height j

def Criterion (sets : I → Finset V) (height : I → ℕ) : Prop :=
  ∀ i, ∃ x, Eligible sets height i x

def Realizes (sets : I → Finset V) (height : I → ℕ) (gap : V → ℕ) : Prop :=
  ∀ i, (∀ x ∈ sets i, gap x ≤ height i) ∧ ∃ x ∈ sets i, gap x = height i

/-- At a point with an eligible constraint, all eligible heights agree.
Use one such height; otherwise the point can have height zero. -/
noncomputable def candidate (sets : I → Finset V) (height : I → ℕ) (x : V) : ℕ := by
  classical
  exact if h : ∃ i, Eligible sets height i x then height (Classical.choose h) else 0

theorem candidate_le (sets : I → Finset V) (height : I → ℕ)
    {i : I} {x : V} (hx : x ∈ sets i) : candidate sets height x ≤ height i := by
  classical
  unfold candidate
  split
  · rename_i h
    exact (Classical.choose_spec h).2 i hx
  · exact Nat.zero_le _

theorem candidate_eq (sets : I → Finset V) (height : I → ℕ)
    {i : I} {x : V} (hx : Eligible sets height i x) :
    candidate sets height x = height i := by
  classical
  have h : ∃ j, Eligible sets height j x := ⟨i, hx⟩
  rw [candidate, dif_pos h]
  exact le_antisymm ((Classical.choose_spec h).2 i hx.1)
    (hx.2 _ (Classical.choose_spec h).1)

theorem candidate_realizes (sets : I → Finset V) (height : I → ℕ)
    (h : Criterion sets height) : Realizes sets height (candidate sets height) := by
  intro i
  obtain ⟨x, hx⟩ := h i
  exact ⟨fun y hy => candidate_le sets height hy,
    x, hx.1, candidate_eq sets height hx⟩

theorem realizes_iff_criterion (sets : I → Finset V) (height : I → ℕ) :
    (∃ gap, Realizes sets height gap) ↔ Criterion sets height := by
  constructor
  · rintro ⟨gap, h⟩ i
    obtain ⟨x, hx, he⟩ := (h i).2
    refine ⟨x, hx, fun j hj => ?_⟩
    rw [← he]
    exact (h j).1 x hj
  · intro h
    exact ⟨candidate sets height, candidate_realizes sets height h⟩

theorem Realizes.sup_eq {sets : I → Finset V} {height : I → ℕ} {gap : V → ℕ}
    (h : Realizes sets height gap) (i : I) : (sets i).sup gap = height i := by
  refine le_antisymm (Finset.sup_le_iff.mpr (h i).1) ?_
  obtain ⟨x, hx, he⟩ := (h i).2
  rw [← he]
  exact Finset.le_sup hx

/-- For positive target maxima, the criterion is both necessary and sufficient,
including when a proposed constraint set is empty. -/
theorem sup_realization_iff (sets : I → Finset V) (height : I → ℕ)
    (hpos : ∀ i, 0 < height i) :
    (∃ gap : V → ℕ, ∀ i, (sets i).sup gap = height i) ↔ Criterion sets height := by
  constructor
  · rintro ⟨gap, h⟩ i
    have hle : height i ≤ (sets i).sup gap := le_of_eq (h i).symm
    obtain ⟨x, hx, hxi⟩ := (Finset.le_sup_iff (hpos i)).mp hle
    refine ⟨x, hx, fun j hj => ?_⟩
    calc
      height i ≤ gap x := hxi
      _ ≤ (sets j).sup gap := Finset.le_sup hj
      _ = height j := h j
  · intro h
    exact ⟨candidate sets height, (candidate_realizes sets height h).sup_eq⟩

/-- The criterion says precisely that no required interval is covered at
every point by constraints having strictly smaller required maxima. -/
theorem criterion_iff_no_lower_cover (sets : I → Finset V) (height : I → ℕ) :
    Criterion sets height ↔
      ∀ i, ¬ (∀ x ∈ sets i, ∃ j, x ∈ sets j ∧ height j < height i) := by
  classical
  constructor
  · intro h i cover
    obtain ⟨x, hx⟩ := h i
    obtain ⟨j, hj, hji⟩ := cover x hx.1
    exact (not_lt_of_ge (hx.2 j hj)) hji
  · intro h i
    by_contra noWitness
    apply h i
    intro x hx
    by_contra noLower
    apply noWitness
    refine ⟨x, hx, fun j hj => ?_⟩
    by_contra hnot
    exact noLower ⟨j, hj, lt_of_not_ge hnot⟩

theorem candidate_le_bound (sets : I → Finset V) (height : I → ℕ)
    (K : ℕ) (hbound : ∀ i, height i ≤ K) (x : V) : candidate sets height x ≤ K := by
  classical
  unfold candidate
  split
  · exact hbound _
  · exact Nat.zero_le _

/-- If target heights lie in [1,K], a realization can be chosen with every
physical gap in [1,K], including gaps unconstrained by any interval. -/
theorem positive_bounded_realization (sets : I → Finset V) (height : I → ℕ)
    (K : ℕ) (hK : 0 < K) (hpos : ∀ i, 0 < height i)
    (hbound : ∀ i, height i ≤ K) (h : Criterion sets height) :
    ∃ gap : V → ℕ, (∀ x, 0 < gap x ∧ gap x ≤ K) ∧
      ∀ i, (sets i).sup gap = height i := by
  let gap : V → ℕ := fun x => max 1 (candidate sets height x)
  have hr : Realizes sets height gap := by
    intro i
    obtain ⟨x, hx⟩ := h i
    refine ⟨fun y hy => max_le (Nat.succ_le_of_lt (hpos i))
      (candidate_le sets height hy), x, hx.1, ?_⟩
    change max 1 (candidate sets height x) = height i
    rw [candidate_eq sets height hx, max_eq_right (Nat.succ_le_of_lt (hpos i))]
  refine ⟨gap, fun x => ?_, hr.sup_eq⟩
  exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _),
    max_le (Nat.succ_le_of_lt hK) (candidate_le_bound sets height K hbound x)⟩

end W19HeightConstraints

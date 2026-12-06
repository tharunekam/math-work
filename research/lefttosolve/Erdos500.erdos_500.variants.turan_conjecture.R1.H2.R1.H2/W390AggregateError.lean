import W390LabelCounts

namespace W390Representatives

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def atTriple {A : Type*} (f : A → A → A → ℝ) (t : LabelTriple A) : ℝ :=
  f t.1 t.2.1 t.2.2

def representativeValue {c : V → I} (r : Choice c) (signal : V → V → V → ℝ)
    (p : LabelTriple I) : ℝ :=
  signal (value r p.1) (value r p.2.1) (value r p.2.2)

noncomputable def originalTableError (c : V → I) (signal : V → V → V → ℝ)
    (table : I → I → I → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ (Finset.univ : Finset (LabelTriple V)).filter (fun t => labels c t ∈ distinctCells I),
    |atTriple signal t - atTriple table (labels c t)|

noncomputable def orderedError (c : V → I) (signal : V → V → V → ℝ) (r : Choice c) : ℝ :=
  ∑ t : LabelTriple V, |atTriple signal t - representativeValue r signal (labels c t)|

def populationWeight (c : V → I) (p : LabelTriple I) : ℝ := cellPopulation c p.1 p.2.1 p.2.2

/-- Every ordered disagreement between a graph signal and its representative pullback is
charged to the original table error, the sampled table error or a repeated class label. -/
theorem orderedError_bound (c : V → I) (M : ℕ) (hmax : ∀ i, Fintype.card (Fiber c i) ≤ M)
    (signal : V → V → V → ℝ) (hs : ∀ a b d, 0 ≤ signal a b d ∧ signal a b d ≤ 1)
    (table : I → I → I → ℝ) (r : Choice c) :
    orderedError c signal r ≤ originalTableError c signal table +
      sampleDiscrepancy (distinctCells I) (populationWeight c) signal table r +
      ((3 * ((Fintype.card V)^2 * M) : ℕ) : ℝ) := by
  classical
  let D := distinctCells I
  let A := (Finset.univ : Finset (LabelTriple V)).filter (fun t => labels c t ∈ D)
  let B := repeatedChoices c
  let err := fun t : LabelTriple V => |atTriple signal t - representativeValue r signal (labels c t)|
  let original := fun t : LabelTriple V => |atTriple signal t - atTriple table (labels c t)|
  let sampled := fun p : LabelTriple I => |representativeValue r signal p - atTriple table p|
  have triangle (t : LabelTriple V) : err t ≤ original t + sampled (labels c t) := by
    let h := atTriple signal t
    let v := representativeValue r signal (labels c t)
    let b := atTriple table (labels c t)
    change |h - v| ≤ |h - b| + |v - b|
    calc
      |h - v| = |(h-b)+(b-v)| := by ring_nf
      _ ≤ |h-b| + |b-v| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm b v]
  have hA : ∑ t ∈ A, err t ≤ originalTableError c signal table +
      sampleDiscrepancy D (populationWeight c) signal table r := by
    calc
      _ ≤ ∑ t ∈ A, (original t + sampled (labels c t)) :=
        Finset.sum_le_sum (fun t _ => triangle t)
      _ = (∑ t ∈ A, original t) + ∑ t ∈ A, sampled (labels c t) := Finset.sum_add_distrib
      _ = _ := congrArg (fun x => (∑ t ∈ A, original t) + x) (sum_cell_constants c D sampled)
  have hB : ∑ t ∈ B, err t ≤ ((3 * ((Fintype.card V)^2 * M) : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        have a := hs t.1 t.2.1 t.2.2
        have b := hs (value r (c t.1)) (value r (c t.2.1)) (value r (c t.2.2))
        change |signal t.1 t.2.1 t.2.2 -
          signal (value r (c t.1)) (value r (c t.2.1)) (value r (c t.2.2))| ≤ 1
        apply abs_le.mpr
        constructor <;> linarith [a.1, a.2, b.1, b.2]
      _ = (B.card : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast repeatedChoices_bound c M hmax
  have split : (∑ t ∈ A, err t) + (∑ t ∈ B, err t) = orderedError c signal r :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun t => labels c t ∈ D) err
  rw [← split]
  exact add_le_add hA hB

omit [Fintype I] [DecidableEq V] in
/-- Summing any raw array by its occupied label cells loses no terms. -/
theorem sum_over_labelCells (c : V → I) (D : Finset (LabelTriple I)) (f : LabelTriple V → ℝ) :
    (∑ t ∈ (Finset.univ : Finset (LabelTriple V)).filter (fun t => labels c t ∈ D), f t) =
      ∑ p ∈ D, ∑ t ∈ labelCell c p, f t := by
  classical
  calc
    _ = ∑ t : LabelTriple V, ∑ p ∈ D, if labels c t = p then f t else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : labels c t ∈ D <;> simp [h]
    _ = ∑ p ∈ D, ∑ t : LabelTriple V, if labels c t = p then f t else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      change (∑ t : LabelTriple V, if labels c t = p then f t else 0) =
        ∑ t ∈ (Finset.univ : Finset (LabelTriple V)).filter (fun t => labels c t = p), f t
      rw [Finset.sum_filter]

omit [DecidableEq V] in
theorem originalTableError_eq (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (signal : V → V → V → ℝ) (table : I → I → I → ℝ) :
    originalTableError c signal table =
      ∑ p ∈ distinctCells I, populationWeight c p * cellDiscrepancy c signal table p := by
  classical
  unfold originalTableError
  rw [sum_over_labelCells]
  apply Finset.sum_congr rfl
  intro p _
  let w : Cell c p.1 p.2.1 p.2.2 → ℝ :=
    fun t => |signal t.1.1 t.2.1.1 t.2.2.1 - atTriple table p|
  have pos : 0 < cellPopulation c p.1 p.2.1 p.2.2 :=
    Nat.mul_pos (hpos p.1) (Nat.mul_pos (hpos p.2.1) (hpos p.2.2))
  have hp : (cellPopulation c p.1 p.2.1 p.2.2 : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  calc
    _ = ∑ t ∈ labelCell c p, |atTriple signal t - atTriple table p| := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    _ = ∑ t : ↥(labelCell c p), w (labelCellEquiv c p t) := by
      change (∑ t ∈ labelCell c p, |atTriple signal t - atTriple table p|) =
        ∑ t : ↥(labelCell c p), |atTriple signal t.val - atTriple table p|
      exact (Finset.sum_coe_sort (labelCell c p)
        (fun t : LabelTriple V => |atTriple signal t - atTriple table p|)).symm
    _ = ∑ t : Cell c p.1 p.2.1 p.2.2, w t := Equiv.sum_comp (labelCellEquiv c p) w
    _ = _ := by
      change _ = (cellPopulation c p.1 p.2.1 p.2.2 : ℝ) *
        ((∑ t : Cell c p.1 p.2.1 p.2.2, w t) / (cellPopulation c p.1 p.2.1 p.2.2 : ℝ))
      exact (div_mul_cancel₀ _ hp).symm.trans (mul_comm _ _)

/-- Sampling doubles the original raw table discrepancy on average; the collision
charge is deterministic and works for blocks of unequal size. -/
theorem mean_orderedError_bound (c : V → I) (hpos : ∀ i, 0 < Fintype.card (Fiber c i))
    (M : ℕ) (hmax : ∀ i, Fintype.card (Fiber c i) ≤ M)
    (signal : V → V → V → ℝ) (hs : ∀ a b d, 0 ≤ signal a b d ∧ signal a b d ≤ 1)
    (table : I → I → I → ℝ) :
    (∑ r : Choice c, orderedError c signal r) / (Fintype.card (Choice c) : ℝ) ≤
      2 * originalTableError c signal table + ((3 * ((Fintype.card V)^2 * M) : ℕ) : ℝ) := by
  classical
  let R : ℝ := Fintype.card (Choice c)
  let L := originalTableError c signal table
  let C : ℝ := ((3 * ((Fintype.card V)^2 * M) : ℕ) : ℝ)
  let sample : Choice c → ℝ :=
    sampleDiscrepancy (c := c) (distinctCells I) (populationWeight c) signal table
  have hR : 0 < R := by
    change 0 < (Fintype.card (Choice c) : ℝ)
    exact_mod_cast card_choice_pos c hpos
  have expect : (∑ r : Choice c, sample r) / R = L :=
    (weighted_discrepancy_mean c hpos (distinctCells I)
      (fun _ h => (Finset.mem_filter.mp h).2) (populationWeight c) signal table).trans
      (originalTableError_eq c hpos signal table).symm
  have total : (∑ r : Choice c, sample r) = L * R :=
    (div_mul_cancel₀ _ hR.ne').symm.trans (congrArg (fun x => x * R) expect)
  have bound : (∑ r : Choice c, orderedError c signal r) ≤ ∑ r : Choice c, (L + sample r + C) :=
    Finset.sum_le_sum (fun r _ => orderedError_bound c M hmax signal hs table r)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at bound
  change (∑ r : Choice c, orderedError c signal r) ≤ R * L + (∑ r : Choice c, sample r) + R * C at bound
  change (∑ r : Choice c, orderedError c signal r) / R ≤ 2*L+C
  apply (div_le_iff₀ hR).mpr
  linarith only [bound, total]

end W390Representatives

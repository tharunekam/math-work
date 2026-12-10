import W863RipsRealization

/-! Coordinate open stars of the finite Rips carrier. Staged; not yet
kernel checked. The contraction is implemented at the level of its
pointwise segment membership, not yet as a bundled homotopy. -/
namespace W863CarrierStars

open Set W863RipsRealization
open scoped BigOperators

variable {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
variable (c : ι → E) (δ : ℝ)

def star (i : ι) : Set ↥(Carrier c δ) :=
  {t | 0 < t.val.val i}

def starInter (F : Finset ι) : Set ↥(Carrier c δ) :=
  {t | ∀ i ∈ F, 0 < t.val.val i}

theorem star_open (i : ι) : IsOpen (star c δ i) :=
  isOpen_lt continuous_const
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val))

theorem stars_cover (t : ↥(Carrier c δ)) :
    ∃ i, t ∈ star c δ i :=
  positive_coordinate t.val

theorem starInter_open (F : Finset ι) : IsOpen (starInter c δ F) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have e : starInter c δ ∅ = Set.univ := by ext t; simp [starInter]
    rw [e]
    exact isOpen_univ
  | insert i F _ ih =>
    have e : starInter c δ (insert i F) = star c δ i ∩ starInter c δ F := by
      ext t
      simp [starInter, star, Finset.mem_insert, or_imp, forall_and]
    rw [e]
    exact (star_open c δ i).inter ih

/-- Nonempty intersections force the indexing set to be a clique. -/
theorem clique_of_mem {F : Finset ι} {t : ↥(Carrier c δ)}
    (ht : t ∈ starInter c δ F) :
    ∀ i ∈ F, ∀ j ∈ F, dist (c i) (c j) < δ :=
  fun i hi j hj => t.property i j (ht i hi) (ht j hj)

/-- Convex interpolation in the standard simplex. -/
def segment (t b : Point ι) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Point ι :=
  ⟨fun i => (1-a) * t.val i + a * b.val i, by
    constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha') (t.property.1 i))
        (mul_nonneg ha (b.property.1 i))
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        t.property.2, b.property.2]
      ring⟩

/-- If the chosen center is supported on F, the straight segment to it
never leaves the star intersection. No convexity of the entire carrier
is asserted. -/
theorem segment_mem {F : Finset ι} (t b : ↥(Carrier c δ))
    (ht : t ∈ starInter c δ F) (hb : b ∈ starInter c δ F)
    (outside : ∀ i, i ∉ F → b.val.val i = 0)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ u : ↥(Carrier c δ), u.val = segment t.val b.val a ha ha' ∧
      u ∈ starInter c δ F := by
  let q := segment t.val b.val a ha ha'
  have supp (i : ι) (hi : 0 < q.val i) : 0 < t.val.val i := by
    by_contra! hz
    have hzero : t.val.val i = 0 := hz.antisymm (t.val.property.1 i)
    have hnot : i ∉ F := fun h => (ht i h).ne' hzero
    have bz := outside i hnot
    change 0 < (1-a) * t.val.val i + a * b.val.val i at hi
    rw [hzero, bz, mul_zero, mul_zero, add_zero] at hi
    exact (lt_irrefl 0) hi
  have hq : q ∈ Carrier c δ := fun i j hi hj => t.property i j (supp i hi) (supp j hj)
  refine ⟨⟨q,hq⟩, rfl, ?_⟩
  intro i hi
  change 0 < (1-a) * t.val.val i + a * b.val.val i
  by_cases h : a = 1
  · simpa [h] using hb i hi
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ha' h)) (ht i hi))
      (mul_nonneg ha (b.val.property.1 i))

end W863CarrierStars

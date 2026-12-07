import ChamberBoundarySphere

/-! Topological frontiers and convex projective faces in the height section. -/
namespace FourPointLines.ChamberEnvelope

open scoped BigOperators

variable {ι V : Type*} [Fintype ι]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (h : ι → V →ₗ[ℝ] ℝ) (e : V)

abbrev SectionPoint := {x : V // height h x = height h e}

def openSection : Set (SectionPoint h e) := {x | ∀ i, 0 < h i x.val}

def closedSection : Set (SectionPoint h e) := {x | closedCell h x.val}

theorem openSection_isOpen [FiniteDimensional ℝ V] : IsOpen (openSection h e) := by
  have eq : openSection h e = ⋂ i, {x : SectionPoint h e | 0 < h i x.val} := by
    ext x
    simp [openSection]
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    ((h i).continuous_of_finiteDimensional.comp continuous_subtype_val)

theorem closedSection_isClosed [FiniteDimensional ℝ V] : IsClosed (closedSection h e) := by
  have eq : closedSection h e = ⋂ i, {x : SectionPoint h e | 0 ≤ h i x.val} := by
    ext x
    simp [closedSection, closedCell]
  rw [eq]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    ((h i).continuous_of_finiteDimensional.comp continuous_subtype_val)

theorem closure_openSection [FiniteDimensional ℝ V] (he : ∀ i, 0 < h i e) :
    closure (openSection h e) = closedSection h e := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (closedSection_isClosed h e)
    exact fun _ hx i => (hx i).le
  · intro x hx
    let f : ℝ → SectionPoint h e := fun t => ⟨x.val + t • (e - x.val), by
      simp only [height, map_add, map_smul, smul_eq_mul, map_sub,
        Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      change height h x.val + t * (height h e - height h x.val) = height h e
      rw [x.property, sub_self, mul_zero, add_zero]⟩
    have hf : Continuous f := by
      apply Continuous.subtype_mk
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hm : Set.MapsTo f (Set.Ioo 0 1) (openSection h e) := by
      intro t ht i
      change 0 < h i (x.val + t • (e - x.val))
      simp only [map_add, map_smul, smul_eq_mul, map_sub]
      have hp := mul_pos ht.1 (he i)
      have hn := mul_nonneg (sub_nonneg.mpr ht.2.le) (hx i)
      nlinarith
    have hz : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
      rw [closure_Ioo (by norm_num)]
      exact ⟨le_rfl, zero_le_one⟩
    have hz' := hm.closure hf hz
    have hf0 : f 0 = x := by
      apply Subtype.ext
      simp [f]
    rwa [hf0] at hz'

theorem frontier_openSection [FiniteDimensional ℝ V] (he : ∀ i, 0 < h i e)
    (x : SectionPoint h e) :
    x ∈ frontier (openSection h e) ↔ boundaryCell h x.val := by
  classical
  rw [frontier, closure_openSection h e he, (openSection_isOpen h e).interior_eq]
  change (closedCell h x.val ∧ ¬ ∀ i, 0 < h i x.val) ↔
    closedCell h x.val ∧ ∃ i, h i x.val = 0
  constructor
  · rintro ⟨hw, hn⟩
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact ⟨hw, i, le_antisymm (le_of_not_gt hi) (hw i)⟩
  · rintro ⟨hw, i, hi⟩
    exact ⟨hw, fun hs => (hs i).ne' hi⟩

/-- A set of active supporting lines cuts out one convex face in the chosen
section. This includes singleton vertices and the entire closed edge. -/
def faceSet (J : Set ι) : Set V :=
  {x | height h x = height h e ∧ closedCell h x ∧ ∀ j ∈ J, h j x = 0}

theorem faceSet_convex (J : Set ι) : Convex ℝ (faceSet h e J) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [height, map_add, map_smul, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    change a * height h x + b * height h y = height h e
    rw [hx.1, hy.1, ← add_mul, hab, one_mul]
  · intro i
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2.1 i)) (mul_nonneg hb (hy.2.1 i))
  · intro j hj
    simp only [map_add, map_smul, smul_eq_mul, hx.2.2 j hj, hy.2.2 j hj, mul_zero, add_zero]

theorem faceSet_pathConnected (J : Set ι) (hne : (faceSet h e J).Nonempty) :
    IsPathConnected (faceSet h e J) := (faceSet_convex h e J).isPathConnected hne

/-- Direction sphere parametrizes the topological frontier inside the
normalizing section, with its subspace topology. -/
noncomputable def sphereFrontierHomeomorph [Nonempty ι] [FiniteDimensional ℝ V]
    (he : ∀ i, 0 < h i e) (sep : ∀ x, (∀ i, h i x = 0) → x = 0) :
    Direction h ≃ₜ ↥(frontier (openSection h e)) := by
  let B : Boundary h e ≃ₜ ↥(frontier (openSection h e)) :=
    { toFun := fun x => ⟨⟨x.val, x.property.2⟩, (frontier_openSection h e he _).mpr x.property.1⟩
      invFun := fun x => ⟨x.val.val, (frontier_openSection h e he _).mp x.property, x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.subtype_mk _
      continuous_invFun := by
        exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact (sphereBoundaryHomeomorph h e he sep).trans B

end FourPointLines.ChamberEnvelope

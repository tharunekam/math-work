import W863SingularInclusion
import W863ModuleClasses

/-! A representative calculus for the canonical map from the registered cycles to
ordinary rational singular homology, including degree zero and naturality under
subspace inclusions. -/

namespace W863SingularClasses

open CategoryTheory
open OMA.S_wp_hodge_conjecture W863SingularChains W863SingularHomology
open W863SingularInclusion W863SubtypeChains W863IntrinsicSupport

variable {E : Type} [TopologicalSpace E]

theorem cycle_iff_dFrom (j : ℕ) (z : Chain j E) :
    IsCycle z ↔ (registeredComplex E).dFrom j z = 0 := by
  let K := registeredComplex E
  cases j with
  | zero =>
    have noNext : ¬(ComplexShape.down ℕ).Rel 0 ((ComplexShape.down ℕ).next 0) := by
      change ¬ _ + 1 = 0
      omega
    change True ↔ K.dFrom 0 z = 0
    rw [K.dFrom_eq_zero noNext]
    exact ⟨fun _ => rfl, fun _ => trivial⟩
  | succ j =>
    have r : (ComplexShape.down ℕ).Rel (j + 1) j := rfl
    change boundary j z = 0 ↔ K.dFrom (j + 1) z = 0
    rw [K.dFrom_eq r, show K.d (j + 1) j = registeredD j E from registeredComplex_d j]
    change boundary j z = 0 ↔ (K.xNextIso r).inv (boundary j z) = 0
    have hz : (K.xNextIso r).inv 0 = 0 := map_zero (K.xNextIso r).inv.hom
    constructor
    · intro h
      exact (congrArg (fun v => (K.xNextIso r).inv v) h).trans hz
    · intro h
      exact (ModuleCat.mono_iff_injective (K.xNextIso r).inv).mp inferInstance (h.trans hz.symm)

theorem range_dTo_iff (j : ℕ) (z : Chain j E) :
    z ∈ LinearMap.range ((registeredComplex E).dTo j).hom ↔
      ∃ v : Chain (j + 1) E, boundary j v = z := by
  let K := registeredComplex E
  have r : (ComplexShape.down ℕ).Rel (j + 1) j := rfl
  have h₁ := K.dTo_eq r
  have h₂ := K.xPrevIso_comp_dTo r
  have d : K.d (j + 1) j = registeredD j E := registeredComplex_d j
  rw [d] at h₁ h₂
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨(K.xPrevIso r).hom v, (ConcreteCategory.congr_hom h₁ v).symm.trans hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨(K.xPrevIso r).inv v, (ConcreteCategory.congr_hom h₂ v).trans hv⟩

noncomputable def registeredClass (j : ℕ) (z : Chain j E) (hz : IsCycle z) :
    (registeredComplex E).homology j :=
  W863ModuleClasses.classOf ((registeredComplex E).sc j) z ((cycle_iff_dFrom j z).mp hz)

theorem registeredClass_eq_iff (j : ℕ) (z w : Chain j E) (hz : IsCycle z) (hw : IsCycle w) :
    registeredClass j z hz = registeredClass j w hw ↔
      ∃ v : Chain (j + 1) E, boundary j v = z - w :=
  (W863ModuleClasses.classOf_eq_iff ((registeredComplex E).sc j) z w _ _).trans
    (range_dTo_iff j (z - w))

theorem exists_registeredClass (j : ℕ) (c : (registeredComplex E).homology j) :
    ∃ z : Chain j E, ∃ hz : IsCycle z, registeredClass j z hz = c := by
  obtain ⟨z, hz, he⟩ := W863ModuleClasses.exists_representative ((registeredComplex E).sc j) c
  exact ⟨z, (cycle_iff_dFrom j z).mpr hz, he⟩

theorem subset_cycle {Y X : Set E} (h : Y ⊆ X) (j : ℕ) (u : Chain j Y) (hu : IsCycle u) :
    IsCycle (subsetChains j h u) := by
  apply (isCycle_includeChains j X _).mp
  rw [include_subsetChains]
  exact (isCycle_includeChains j Y u).mpr hu

set_option maxHeartbeats 10000000 in
theorem registeredClass_inclusion {Y X : Set E} (h : Y ⊆ X) (j : ℕ) (u : Chain j Y)
    (hu : IsCycle u) :
    HomologicalComplex.homologyMap (registeredInclusion h) j (registeredClass j u hu) =
      registeredClass j (subsetChains j h u) (subset_cycle h j u hu) := by
  let F := HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) j
  let φ := F.map (registeredInclusion h)
  have ey : φ.τ₂ u = subsetChains j h u :=
    ConcreteCategory.congr_hom (registeredInclusion_f h j) u
  have hy : IsCycle (φ.τ₂ u : Chain j X) := ey.symm ▸ subset_cycle h j u hu
  have eqn := W863ModuleClasses.classOf_map φ u ((cycle_iff_dFrom j u).mp hu)
    ((cycle_iff_dFrom j _).mp hy)
  change HomologicalComplex.homologyMap (registeredInclusion h) j (registeredClass j u hu) =
    registeredClass j (φ.τ₂ u) hy at eqn
  simpa only [ey] using eqn

/-- The actual singular homology object of the coefficient module ℚ. -/
noncomputable abbrev rationalHomology (j : ℕ) (E : Type) [TopologicalSpace E] :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj coefficients).obj
    (TopCat.of E)

/-- The ordinary rational singular homology class represented by a registered cycle. -/
noncomputable def singularClass (j : ℕ) (z : Chain j E) (hz : IsCycle z) : rationalHomology j E :=
  (homologyIso j E).inv (registeredClass j z hz)

theorem singularClass_eq_iff (j : ℕ) (z w : Chain j E) (hz : IsCycle z) (hw : IsCycle w) :
    singularClass j z hz = singularClass j w hw ↔
      ∃ v : Chain (j + 1) E, boundary j v = z - w := by
  rw [← registeredClass_eq_iff j z w hz hw]
  exact ⟨fun h => (ModuleCat.mono_iff_injective (homologyIso j E).inv).mp inferInstance h,
    congrArg (fun a => (homologyIso j E).inv a)⟩

theorem exists_singularClass (j : ℕ) (c : rationalHomology j E) :
    ∃ z : Chain j E, ∃ hz : IsCycle z, singularClass j z hz = c := by
  obtain ⟨z, hz, he⟩ := exists_registeredClass j ((homologyIso j E).hom c)
  refine ⟨z, hz, ?_⟩
  simp only [singularClass, he, ModuleCat.inv_hom_apply]

theorem singularClass_inclusion {Y X : Set E} (h : Y ⊆ X) (j : ℕ) (u : Chain j Y)
    (hu : IsCycle u) :
    homologyInclusion j h (singularClass j u hu) =
      singularClass j (subsetChains j h u) (subset_cycle h j u hu) := by
  apply (ModuleCat.mono_iff_injective (homologyIso j X).hom).mp inferInstance
  calc
    _ = HomologicalComplex.homologyMap (registeredInclusion h) j
          ((homologyIso j Y).hom (singularClass j u hu)) :=
      ConcreteCategory.congr_hom (inclusion_homology_naturality h j) _
    _ = _ := by simp only [singularClass, ModuleCat.hom_inv_apply, registeredClass_inclusion]

end W863SingularClasses

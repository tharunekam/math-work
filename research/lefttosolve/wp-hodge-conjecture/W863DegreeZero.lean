import W863ConnectedVertices
import W863GlobalSmoothing

/-! The ordinary comparison in degree zero is surjective for every subset:
all vertices are smooth. For a connected registered variety it is an
isomorphism, and both copies of H₀ are canonically identified with ℚ by
augmentation. The argument constructs global smooth fillings and does not
assume any higher-degree comparison or a singular subdivision theorem. -/

namespace W863DegreeZero

open OMA.S_wp_hodge_conjecture
open W863AugmentedCone (augmentation augmentation_boundary smooth_vertex)
open W863ConnectedVertices W863SmoothSupport W863SmoothComparison
open W863SubtypeChains W863SingularClasses W863SupportClasses

variable {n : ℕ}
local notation "E" => HSpace n

/-- Augmentation on smooth degree-zero homology makes sense for every subset. -/
noncomputable def augmentationMap (X : Set E) : SmoothHomology 0 X →ₗ[ℚ] ℚ :=
  (smoothBoundaries 0 X).liftQ ((augmentation E).comp (smoothCycles 0 X).subtype) (by
    intro z hz
    obtain ⟨b, _, _, hb⟩ := (mem_smoothBoundaries 0 X z).mp hz
    change augmentation E z.val = 0
    rw [← hb]
    exact augmentation_boundary E b)

theorem augmentationMap_mk (X : Set E) (z : smoothCycles 0 X) :
    augmentationMap X ((smoothBoundaries 0 X).mkQ z) = augmentation E z.val := rfl

theorem augmentationMap_vertex (X : Set E) (p : X) :
    augmentationMap X (vertexClass X p) = 1 := augmentation_vertex p.val

/-- In degree zero every ordinary subspace class is represented by a smooth
ambient supported cycle, including for disconnected or empty X. -/
theorem comparison_surjective (X : Set E) : Function.Surjective (comparison 0 X) := by
  intro q
  obtain ⟨a, ha, hq⟩ := exists_singularClass 0 q
  have hmem : includeChains 0 X a ∈ supportedChains 0 X := by
    change includeChains 0 X a ∈ Finsupp.supported ℚ ℚ _
    rw [← range_includeChains]
    exact ⟨a, rfl⟩
  let z : smoothCycles 0 X := ⟨includeChains 0 X a, (mem_smoothCycles 0 X _).mpr
    ⟨⟨(mem_supportedChains X _).mp hmem, fun s _ => smooth_vertex s⟩, trivial⟩⟩
  have he : intrinsic 0 X z = a := includeChains_injective 0 X (include_intrinsic 0 X z)
  refine ⟨(smoothBoundaries 0 X).mkQ z, ?_⟩
  calc
    _ = singularClass 0 (intrinsic 0 X z) (intrinsic_cycle 0 X z) := rfl
    _ = singularClass 0 a ha := by simp only [he]
    _ = _ := hq

/-- The full global smooth filling criterion on a connected registered X. -/
theorem smooth_filling_iff {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) (c : Chain 0 (HSpace m)) (inside : ChainIn Y c) :
    (∃ b : Chain 1 (HSpace m), ChainIn Y b ∧ IsSmoothChain b ∧ boundary 0 b = c) ↔
      augmentation (HSpace m) c = 0 := by
  refine Iff.intro ?_ ?_
  · rintro ⟨b, _, _, hb⟩
    exact (congrArg (augmentation (HSpace m)) hb).symm.trans (augmentation_boundary (HSpace m) b)
  · intro h
    obtain ⟨x, hx⟩ := hX.2.1.nonempty
    let p : Y := ⟨x, hx⟩
    let z : smoothCycles 0 Y := ⟨c, (mem_smoothCycles 0 Y c).mpr
      ⟨⟨inside, fun s _ => smooth_vertex s⟩, trivial⟩⟩
    have zero : (smoothBoundaries 0 Y).mkQ z = 0 :=
      (class_eq_augmentation_smul hX p z).trans (by
        change augmentation (HSpace m) c • vertexClass Y p = 0
        rw [h, zero_smul])
    have hz : z ∈ smoothBoundaries 0 Y := (Submodule.Quotient.mk_eq_zero _).mp zero
    exact (mem_smoothBoundaries 0 Y z).mp hz

theorem comparison_injective {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) : Function.Injective (comparison 0 Y) :=
  (W863GlobalSmoothing.bijective hX 0).1

theorem smoothBoundaries_eq_ker {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) :
    smoothBoundaries 0 Y = LinearMap.ker (cycleToHomology 0 Y) := by
  apply le_antisymm (smoothBoundaries_le_ker 0 Y)
  intro z hz
  have hzero : cycleToHomology 0 Y z = 0 := hz
  have hq : (smoothBoundaries 0 Y).mkQ z = 0 :=
    (W863GlobalSmoothing.bijective hX 0).1
      ((comparison_mk 0 Y z).trans (hzero.trans (map_zero (comparison 0 Y)).symm))
  exact (Submodule.Quotient.mk_eq_zero _).mp hq

/-- Every smooth homology class in degree zero equals its augmentation times
the class of any chosen vertex. -/
theorem normalize {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) (p : Y) (q : SmoothHomology 0 Y) :
    q = augmentationMap Y q • vertexClass Y p := by
  obtain ⟨z, rfl⟩ := (smoothBoundaries 0 Y).mkQ_surjective q
  exact (class_eq_augmentation_smul hX p z).trans
    (congrArg (fun a : ℚ => a • vertexClass Y p) (augmentationMap_mk Y z).symm)

noncomputable def augmentationEquiv {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) : SmoothHomology 0 Y ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective (augmentationMap Y) (by
    obtain ⟨x, hx⟩ := hX.2.1.nonempty
    let p : Y := ⟨x, hx⟩
    constructor
    · intro q r h
      exact (normalize hX p q).trans ((congrArg (fun c : ℚ => c • vertexClass Y p) h).trans
        (normalize hX p r).symm)
    · intro a
      refine ⟨a • vertexClass Y p, ?_⟩
      rw [map_smul, augmentationMap_vertex, smul_eq_mul, mul_one])

noncomputable def comparisonEquiv {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) :
    SmoothHomology 0 Y ≃ₗ[ℚ] rationalHomology 0 Y :=
  W863GlobalSmoothing.equivalence hX 0

noncomputable def ordinaryAugmentationEquiv {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) :
    rationalHomology 0 Y ≃ₗ[ℚ] ℚ :=
  (comparisonEquiv hX).symm.trans (augmentationEquiv hX)

theorem ordinaryAugmentation_class {m e : ℕ} {Y : Set (HSpace m)}
    (hX : SmoothProj m e Y) (z : smoothCycles 0 Y) :
    ordinaryAugmentationEquiv hX (cycleToHomology 0 Y z) = augmentation (HSpace m) z.val := by
  change augmentationEquiv hX ((comparisonEquiv hX).symm (cycleToHomology 0 Y z)) = _
  have he : (comparisonEquiv hX) ((smoothBoundaries 0 Y).mkQ z) = cycleToHomology 0 Y z := rfl
  exact (congrArg (fun q => augmentationEquiv hX ((comparisonEquiv hX).symm q)) he.symm).trans
    ((congrArg (augmentationEquiv hX) ((comparisonEquiv hX).symm_apply_apply _)).trans
      (augmentationMap_mk Y z))

end W863DegreeZero

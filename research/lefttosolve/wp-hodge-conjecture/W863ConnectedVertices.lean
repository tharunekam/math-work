import W863LocalAugmentation
import Mathlib.Topology.LocallyConstant.Basic

/-! Degree-zero smooth homology on a connected registered variety. The class
of a vertex is locally constant by the chart augmentation theorem, hence
constant by connectedness. No subdivision theorem is used. -/

namespace W863ConnectedVertices

open OMA.S_wp_hodge_conjecture W863SmoothSupport W863SmoothComparison
open W863AugmentedCone W863SupportClasses
open Filter Set
open scoped Topology BigOperators

variable {n : ℕ}
local notation "E" => HSpace n

noncomputable def vertex (x : E) : Chain 0 E := Finsupp.single (ContinuousMap.const _ x) 1

theorem vertex_in {Y : Set E} {x : E} (hx : x ∈ Y) : ChainIn Y (vertex x) :=
  (mem_supportedChains Y _).mp (Finsupp.single_mem_supported ℚ (1 : ℚ)
    (show ∀ t : BarySimplex 0, (ContinuousMap.const _ x) t ∈ Y from fun _ => hx))

theorem augmentation_vertex (x : E) : augmentation E (vertex x) = 1 :=
  augmentation_single E _ _

noncomputable def vertexCycle (X : Set E) (x : X) : smoothCycles 0 X :=
  ⟨vertex x.val, (mem_smoothCycles 0 X _).mpr
    ⟨⟨vertex_in x.property, fun s _ => smooth_vertex s⟩, trivial⟩⟩

noncomputable def vertexClass (X : Set E) (x : X) : SmoothHomology 0 X :=
  (smoothBoundaries 0 X).mkQ (vertexCycle X x)

/-- The local chart filling theorem identifies all vertices of each smaller
patch already in the smooth homology of the entire ambient X. -/
theorem vertexClass_locallyConstant {d : ℕ} {X : Set E} (hX : SmoothProj n d X) :
    IsLocallyConstant (vertexClass X) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨Y, near, sub, fill, _⟩ :=
    W863LocalAugmentation.basis hX x.property (N := univ) univ_mem
  have hx : x.val ∈ Y := mem_of_mem_nhdsWithin x.property near
  have coeWithin : Tendsto (fun a : X => a.val) (𝓝 x) (𝓝[X] x.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      Eventually.of_forall fun a => a.property⟩
  filter_upwards [coeWithin near] with y hy
  let z := vertexCycle X y - vertexCycle X x
  have inside : ChainIn Y z.val := (mem_supportedChains Y _).mp
    ((supportedChains 0 Y).sub_mem ((mem_supportedChains Y _).mpr (vertex_in hy))
      ((mem_supportedChains Y _).mpr (vertex_in hx)))
  have zero : augmentation E z.val = 0 := by
    change augmentation E (vertex y.val - vertex x.val) = 0
    rw [map_sub, augmentation_vertex, augmentation_vertex, sub_self]
  obtain ⟨b, hb, hs, he⟩ := (fill z.val inside).mpr zero
  apply (Submodule.Quotient.eq (smoothBoundaries 0 X)).mpr
  exact (mem_smoothBoundaries 0 X z).mpr ⟨b, fun a ha t => (sub (hb a ha t)).1, hs, he⟩

theorem vertexClass_eq {d : ℕ} {X : Set E} (hX : SmoothProj n d X) (x y : X) :
    vertexClass X x = vertexClass X y := by
  letI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp hX.2.1.isPreconnected
  exact (vertexClass_locallyConstant hX).apply_eq_of_preconnectedSpace x y

/-- Every rational zero-cycle has precisely its coefficient sum times any
chosen vertex class. Repeated vertex labels are handled in the Finsupp model. -/
theorem class_eq_augmentation_smul {d : ℕ} {X : Set E} (hX : SmoothProj n d X) (p : X)
    (c : smoothCycles 0 X) :
    (smoothBoundaries 0 X).mkQ c = augmentation E c.val • vertexClass X p := by
  classical
  have inside := ((mem_smoothCycles 0 X c.val).mp c.property).1.1
  let v (s : {a // a ∈ c.val.support}) : X :=
    ⟨s.val default, inside s.val (Finsupp.mem_support_iff.mp s.property) default⟩
  have simplexEq (s : {a // a ∈ c.val.support}) :
      ContinuousMap.const (BarySimplex 0) (v s).val = s.val :=
    ContinuousMap.ext fun t => congrArg s.val (Subsingleton.elim default t)
  have dec : (∑ s ∈ c.val.support.attach, c.val s.val • vertexCycle X (v s)) = c := by
    apply Subtype.ext
    change (smoothCycles 0 X).subtype (∑ s ∈ c.val.support.attach,
      c.val s.val • vertexCycle X (v s)) = c.val
    rw [map_sum]
    calc
      _ = ∑ s ∈ c.val.support.attach, Finsupp.single s.val (c.val s.val) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        change c.val s.val • Finsupp.single (ContinuousMap.const _ (v s).val) (1 : ℚ) = _
        rw [simplexEq, Finsupp.smul_single, smul_eq_mul, mul_one]
      _ = ∑ s ∈ c.val.support, Finsupp.single s (c.val s) :=
        Finset.sum_attach _ (fun s => Finsupp.single s (c.val s))
      _ = c.val := Finsupp.sum_single c.val
  calc
    (smoothBoundaries 0 X).mkQ c =
        (smoothBoundaries 0 X).mkQ (∑ s ∈ c.val.support.attach, c.val s.val • vertexCycle X (v s)) :=
      congrArg _ dec.symm
    _ = ∑ s ∈ c.val.support.attach, c.val s.val • vertexClass X p := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul]
      exact congrArg (fun z : SmoothHomology 0 X => c.val s.val • z) (vertexClass_eq hX (v s) p)
    _ = (∑ s ∈ c.val.support, c.val s) • vertexClass X p := by
      rw [← Finset.sum_smul, Finset.sum_attach]
    _ = _ := by rw [augmentation_eq_sum]

end W863ConnectedVertices

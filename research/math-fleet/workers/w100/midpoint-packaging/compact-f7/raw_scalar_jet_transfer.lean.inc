noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)
open EuclideanMidpointRigidity (Cubic K MidpointJetEquations amplitude directionProfile_apply
  JetScalarAmplitudeLaw cubicNormedAddCommGroup cubicNormedSpace)
namespace MidpointCatalogJets

def quarticTensor {d : ℕ} (B : Space d → ConnectionTensor d) (p h : Space d) : Space d :=
  2 • B p h ((fderiv ℝ B p h) h h) + 5 • (fderiv ℝ B p (B p h h)) h h -
    4 • (fderiv ℝ B p h) h (B p h h)

/-- The universal scalar amplitude law stated with the catalog's unbundled tensors. -/
def RawScalarJetAmplitudeLaw : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsPreconnected Ω → ContDiffOn ℝ ∞ B Ω → (∀ p ∈ Ω, CubicSymmetric (B p)) →
    (∀ p ∈ Ω, ∀ h : Space d, quarticTensor B p h = 0) →
    (∀ p ∈ Ω, ∀ h : Space d, sixthTensor B p h = 0) →
    ∃ a : ℝ, ∀ p ∈ Ω, sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) = a

private def boundedReadout {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (read : F → G)
    (add : ∀ x y, read (x+y) = read x + read y)
    (smul : ∀ (r : ℝ) x, read (r • x) = r • read x)
    (bound : ∀ x, ‖read x‖ ≤ ‖x‖) : F →L[ℝ] G :=
  let L : F →ₗ[ℝ] G := { toFun := read, map_add' := add, map_smul' := smul }
  L.mkContinuous 1 (fun x ↦ by
    change ‖read x‖ ≤ (1 : ℝ) * ‖x‖
    simpa only [one_mul] using bound x)

private def tensorMap (d : ℕ) : Cubic d →L[ℝ] ConnectionTensor d :=
  @boundedReadout (Cubic d) (ConnectionTensor d) (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _
    (fun c ↦ c.val) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ le_rfl)

private theorem native_scalar_law_of_readout (raw : RawScalarJetAmplitudeLaw)
    (sixth : ∀ {d : ℕ} (F : Space d → Cubic d) (p h : Space d), ContDiffAt ℝ ∞ F p →
      EuclideanMidpointRigidity.Jet.value EuclideanMidpointRigidity.Jet.affineSixth
        (EuclideanMidpointRigidity.Jet.Tree.realize (EuclideanMidpointRigidity.Jet.fieldDerivatives F p) h) 0 +
      EuclideanMidpointRigidity.Jet.value EuclideanMidpointRigidity.Jet.higherSixth
        (EuclideanMidpointRigidity.Jet.Tree.realize (EuclideanMidpointRigidity.Jet.fieldDerivatives F p) h) 0 =
        sixthTensor (tensorMap d ∘ F) p h) : JetScalarAmplitudeLaw := by
  intro d Ω F hΩ connected smooth jets
  let L := tensorMap d
  let B : Space d → ConnectionTensor d := L ∘ F
  have read (c : Cubic d) : L c = c.val := rfl
  have smoothB : ContDiffOn ℝ ∞ B Ω :=
    (MidpointCatalogBridge.FixedProduct.cubic_readout smooth).1
  have coeff (p : Space d) (hp : p ∈ Ω) (v : Space d) :
      fderiv ℝ B p v = (fderiv ℝ F p v : Cubic d).val :=
    ((MidpointCatalogBridge.FixedProduct.cubic_readout smooth).2 p (hΩ.mem_nhds hp) v).symm
  have sym (p : Space d) (_ : p ∈ Ω) : CubicSymmetric (B p) := by
    intro u v w
    change ⟪K (F p) u v,w⟫_ℝ = ⟪K (F p) v u,w⟫_ℝ ∧
      ⟪K (F p) u v,w⟫_ℝ = ⟪K (F p) u w,v⟫_ℝ
    exact ⟨congrArg (fun a : Space d ↦ ⟪a,w⟫_ℝ) ((F p).property.1 u v),
      ((F p).property.2 u v w).trans (real_inner_comm _ _)⟩
  have fourth (p : Space d) (hp : p ∈ Ω) (h : Space d) : quarticTensor B p h = 0 := by
    simp only [quarticTensor, coeff p hp]
    exact jets.quartic hp h
  have sixthB (p : Space d) (hp : p ∈ Ω) (h : Space d) : sixthTensor B p h = 0 :=
    (sixth F p h (smooth.contDiffAt (hΩ.mem_nhds hp))).symm.trans (jets.sixth hp h)
  obtain ⟨a, height⟩ := raw d Ω B hΩ connected smoothB sym fourth sixthB
  refine ⟨a, ?_⟩
  intro p hp
  have level : amplitude (F p) = sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) := by
    simp only [amplitude, directionProfile_apply, K, B, Function.comp_apply, read]
  exact level.trans (height p hp)

/-- A scalar law on catalog tensors supplies the scalar law on bundled cubic fields. -/
theorem native_scalar_law_of_raw (raw : RawScalarJetAmplitudeLaw) : JetScalarAmplitudeLaw :=
  native_scalar_law_of_readout raw fun {d} F p h smooth ↦
    EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor (tensorMap d)
      (fun _ _ _ ↦ rfl) F p h smooth

#print axioms native_scalar_law_of_raw
end MidpointCatalogJets
end

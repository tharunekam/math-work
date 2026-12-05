
noncomputable section
open Set
open scoped ContDiff
namespace EuclideanMidpointRigidity
def JetScalarAmplitudeLaw : Prop :=
  ∀ (n : ℕ) (U : Set (Space n)) (G : Space n → Cubic n),
    IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ G U → MidpointJetEquations U G →
    ∃ a : ℝ, ∀ p ∈ U, amplitude (G p) = a

end EuclideanMidpointRigidity
end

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

private theorem linear_fderiv_value {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : F →L[ℝ] V) (G : E → F) (p v : E) (smooth : ContDiffAt ℝ ∞ G p) :
    fderiv ℝ (L ∘ G) p v = L (fderiv ℝ G p v) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp p (smooth.differentiableAt (by simp)).hasFDerivAt).fderiv v

private theorem symmetricJet_congr {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {F G : E → V} {p : E}
    (same : F =ᶠ[𝓝 p] G) (ds : List E) : symmetricJet F p ds = symmetricJet G p ds := by
  unfold symmetricJet
  rw [(same.iteratedFDeriv (𝕜 := ℝ) ds.length).eq_of_nhds]

private theorem sixthTensor_congr {d : ℕ} {F G : Space d → ConnectionTensor d} {p : Space d}
    (same : F =ᶠ[𝓝 p] G) (h : Space d) : sixthTensor F p h = sixthTensor G p h :=
  congrArg (fun node : List (Space d) → Space d → Space d → Space d ↦ sixthValue node h)
    (funext fun ds ↦ funext fun u ↦ funext fun v ↦
      congrArg (fun c : ConnectionTensor d ↦ c u v) (symmetricJet_congr same ds))

/-- Lift an arbitrary raw symmetric field locally, including its Fréchet derivatives.
The scalar envelope law for bundled cubic-valued fields then applies to the catalog field. -/
theorem raw_scalar_law_of_native (native : JetScalarAmplitudeLaw) : RawScalarJetAmplitudeLaw := by
  intro d Ω B hΩ connected smooth sym fourth sixth
  obtain ⟨F, smoothF, agree⟩ :=
    MidpointCatalogBridge.smooth_lift (EuclideanMidpointRigidity.cubicSubspace d)
      smooth (fun q hq ↦ MidpointCatalogBridge.symmetric_tensor (sym q hq))
  let L := tensorMap d
  have germ (p : Space d) (hp : p ∈ Ω) : L ∘ F =ᶠ[𝓝 p] B :=
    (show ∀ᶠ x in 𝓝 p, x ∈ Ω from hΩ.mem_nhds hp).mono fun x hx ↦ agree x hx
  have coeff (p : Space d) (hp : p ∈ Ω) (v : Space d) :
      fderiv ℝ B p v = (fderiv ℝ F p v : Cubic d).val :=
    (DFunLike.congr_fun ((germ p hp).fderiv_eq (𝕜 := ℝ)).symm v).trans
      (@linear_fderiv_value (Space d) (Cubic d) (ConnectionTensor d) _ _
        (cubicNormedAddCommGroup d) (cubicNormedSpace d) _ _ L F p v
        (smoothF.contDiffAt (hΩ.mem_nhds hp)))
  have nativeFourth : EuclideanMidpointRigidity.QuarticOn Ω F := by
    intro p hp h
    have eq := fourth p hp h
    simp only [quarticTensor, coeff p hp] at eq
    rw [← agree p hp] at eq
    exact eq
  have jets : MidpointJetEquations Ω F :=
    ⟨nativeFourth, fun {p} hp h ↦
      (EuclideanMidpointRigidity.Jet.sixth_value_as_catalog_tensor L
        (fun _ _ _ ↦ rfl) F p h (smoothF.contDiffAt (hΩ.mem_nhds hp))).trans
        ((sixthTensor_congr (germ p hp) h).trans (sixth p hp h))⟩
  obtain ⟨a, height⟩ := native d Ω F hΩ connected smoothF jets
  refine ⟨a, ?_⟩
  intro p hp
  have level : amplitude (F p) =
      sSup ((fun z : Space d ↦ inner ℝ (B p z z) z) '' closedBall 0 1) := by
    simp only [amplitude, directionProfile_apply, K, agree p hp]
  exact level.symm.trans (height p hp)

/-- The quartic and sixth-order catalog identities force constant scalar amplitude
on every open preconnected domain. -/
theorem raw_scalar_amplitude_of_midpoint_jets : RawScalarJetAmplitudeLaw :=
  raw_scalar_law_of_native fun _ _ _ hΩ connected smooth jets ↦
    EuclideanMidpointRigidity.scalar_amplitude_of_midpoint_jets hΩ connected smooth jets

#print axioms raw_scalar_law_of_native
#print axioms raw_scalar_amplitude_of_midpoint_jets
end MidpointCatalogJets
end

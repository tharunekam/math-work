import OMAStatements.S_arxiv_2609_07551
import Mathlib

/-
JD Jones proved Euclidean midpoint rigidity. Source commit 4929a3c843e8b8c2905581575d9d5644694e0c79.
The catalog tensor/closed-endpoint interface was added in the W100 research branch.
MIT License

Copyright (c) 2026 JD Jones

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

noncomputable section
open Set Filter Metric
open scoped ContDiff Topology InnerProductSpace
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric)

namespace MidpointCatalogBridge.QuarticDetection
variable {d : ℕ}

abbrev FirstJet (d : ℕ) := Space d →L[ℝ] ConnectionTensor d

/-- Linear first-jet obstruction from the quartic midpoint expansion. -/
def quartic (c : ConnectionTensor d) (J : FirstJet d) (h : Space d) : Space d :=
  2 • c h ((J h) h h) + 5 • (J (c h h)) h h - 4 • (J h) h (c h h)

/-- Every symmetric first jet in the quartic kernel vanishes. -/
def Detects (c : ConnectionTensor d) : Prop :=
  ∀ J : FirstJet d, (∀ l : Space d, CubicSymmetric (J l)) →
    (∀ h : Space d, quartic c J h = 0) → J = 0

private theorem quartic_continuous (h : Space d) :
    Continuous (fun z : ConnectionTensor d × FirstJet d ↦ quartic z.1 z.2 h) := by
  unfold quartic
  fun_prop

private theorem quartic_smul (c : ConnectionTensor d) (r : ℝ) (J : FirstJet d) (h : Space d) :
    quartic c (r • J) h = r • quartic c J h := by
  simp only [quartic, ContinuousLinearMap.smul_apply, map_smul]
  module

private theorem symmetric_smul (r : ℝ) {c : ConnectionTensor d} (sym : CubicSymmetric c) :
    CubicSymmetric (r • c) := by
  intro u v w
  obtain ⟨one,two⟩ := sym u v w
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  exact ⟨congrArg (fun x : ℝ ↦ r*x) one, congrArg (fun x : ℝ ↦ r*x) two⟩

private theorem closed_symmetric_jets :
    IsClosed {J : FirstJet d | ∀ l : Space d, CubicSymmetric (J l)} := by
  simp only [CubicSymmetric, Set.ofPred_forall, Set.ofPred_and]
  refine isClosed_iInter fun l ↦ isClosed_iInter fun u ↦
    isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ ?_
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

/-- Detecting all symmetric first jets is open in the finite-dimensional coefficient tensor. -/
theorem isOpen_detects (d : ℕ) : IsOpen {c : ConnectionTensor d | Detects c} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  let S := sphere (0 : FirstJet d) 1 ∩ {J | ∀ l : Space d, CubicSymmetric (J l)}
  have compact : IsCompact S := (isCompact_sphere _ _).inter_right closed_symmetric_jets
  have uniform : ∀ᶠ a in 𝓝 c, ∀ J ∈ S, ∃ h : Space d, quartic a J h ≠ 0 := by
    apply compact.eventually_forall_of_forall_eventually
    intro J hJ
    have nonzero : J ≠ 0 := by
      have hn : ‖J‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hJ.1
      intro zero
      rw [zero,norm_zero] at hn
      exact zero_ne_one hn
    obtain ⟨h, witness⟩ : ∃ h : Space d, quartic c J h ≠ 0 := by
      by_contra! all
      exact nonzero (hc J hJ.2 all)
    have nearby := (quartic_continuous h).continuousAt.eventually_ne
      (show (fun z : ConnectionTensor d × FirstJet d ↦ quartic z.1 z.2 h) (c,J) ≠ 0 from witness)
    exact nearby.mono fun z hz ↦ ⟨h,hz⟩
  filter_upwards [uniform] with a ha
  intro J sym vanish
  by_contra nonzero
  have positive := norm_pos_iff.mpr nonzero
  let N := ‖J‖⁻¹ • J
  have unit : ‖N‖ = 1 := by
    rw [show N = ‖J‖⁻¹ • J from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr positive), inv_mul_cancel₀ positive.ne']
  have symmetric (v : Space d) : CubicSymmetric (N v) := symmetric_smul _ (sym v)
  have member : N ∈ S := ⟨by simpa only [mem_sphere,dist_zero_right] using unit, symmetric⟩
  obtain ⟨h, witness⟩ := ha N member
  exact witness (by rw [show N = ‖J‖⁻¹ • J from rfl, quartic_smul, vanish, smul_zero])

/-- If a smooth field has zero derivative over an open set of values, each fiber it
meets there is open and closed relative to its preconnected domain. -/
theorem constant_of_open_detection {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω : Set E} {F : E → V} {L : Set V}
    (hΩ : IsOpen Ω) (conn : IsPreconnected Ω) (smooth : DifferentiableOn ℝ F Ω)
    (openL : IsOpen L) (zero : ∀ x ∈ Ω, F x ∈ L → fderiv ℝ F x = 0)
    {p : E} (hp : p ∈ Ω) (hit : F p ∈ L) : ∀ q ∈ Ω, F q = F p := by
  let U := Ω ∩ F ⁻¹' L
  have openU : IsOpen U := smooth.continuousOn.isOpen_inter_preimage hΩ openL
  have derivative : U.EqOn (fderiv ℝ F) 0 := by
    intro x hx
    exact zero x hx.1 hx.2
  have fiber : IsOpen (Ω ∩ F ⁻¹' {F p}) := by
    have known := openU.isOpen_inter_preimage_of_fderiv_eq_zero
      (smooth.mono inter_subset_left) derivative {F p}
    convert known using 1
    ext x
    change (x ∈ Ω ∧ F x = F p) ↔ ((x ∈ Ω ∧ F x ∈ L) ∧ F x = F p)
    exact ⟨fun hx ↦ ⟨⟨hx.1,hx.2.symm ▸ hit⟩,hx.2⟩,fun hx ↦ ⟨hx.1.1,hx.2⟩⟩
  let outside := Ω ∩ F ⁻¹' ({F p}ᶜ)
  have openV : IsOpen outside := smooth.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have disjoint : Disjoint (Ω ∩ F ⁻¹' {F p}) outside := Set.disjoint_left.mpr fun _ hu hv ↦ hv.2 hu.2
  have cover : Ω ⊆ (Ω ∩ F ⁻¹' {F p}) ∪ outside := by
    intro x hx
    by_cases eq : F x = F p
    · exact Or.inl ⟨hx,eq⟩
    · exact Or.inr ⟨hx,eq⟩
  have subset := conn.subset_left_of_subset_union fiber openV disjoint cover ⟨p,hp,hp,rfl⟩
  exact fun q hq ↦ (subset hq).2

private def entry (u v w : Space d) : ConnectionTensor d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ ⟪c u v, w⟫_ℝ
      map_add' := by intro c b; simp
      map_smul' := by intro r c; simp [real_inner_smul_left] }

private theorem derivative_symmetric {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    {p : Space d} (near : Ω ∈ 𝓝 p) (smooth : ContDiffOn ℝ ∞ B Ω)
    (sym : ∀ x ∈ Ω, CubicSymmetric (B x)) (v : Space d) : CubicSymmetric (fderiv ℝ B p v) := by
  have hd := ((smooth.contDiffAt near).differentiableAt (by simp)).hasFDerivAt
  have comparison (L R : ConnectionTensor d →L[ℝ] ℝ)
      (eq : ∀ x ∈ Ω, L (B x) = R (B x)) : L (fderiv ℝ B p v) = R (fderiv ℝ B p v) := by
    have germ : R ∘ B =ᶠ[𝓝 p] L ∘ B :=
      (show ∀ᶠ x in 𝓝 p, x ∈ Ω from near).mono fun x hx ↦ (eq x hx).symm
    have dl := (L.hasFDerivAt.comp p hd).congr_of_eventuallyEq germ
    exact DFunLike.congr_fun (dl.unique (R.hasFDerivAt.comp p hd)) v
  intro u w z
  exact ⟨comparison (entry u w z) (entry w u z) (fun x hx ↦ (sym x hx u w z).1),
    comparison (entry u w z) (entry u z w) (fun x hx ↦ (sym x hx u w z).2)⟩

/-- A single tensor with injective quartic first-jet obstruction forces the entire
smooth, symmetric, quartic-constrained field to be constant. -/
theorem constant_of_detecting_value {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    (hΩ : IsOpen Ω) (conn : IsPreconnected Ω) (smooth : ContDiffOn ℝ ∞ B Ω)
    (sym : ∀ x ∈ Ω, CubicSymmetric (B x))
    (equation : ∀ x ∈ Ω, ∀ h : Space d, quartic (B x) (fderiv ℝ B x) h = 0)
    {p : Space d} (hp : p ∈ Ω) (hit : Detects (B p)) : ∀ q ∈ Ω, B q = B p :=
  constant_of_open_detection hΩ conn (smooth.differentiableOn (by simp)) (isOpen_detects d)
    (fun x hx active ↦ active (fderiv ℝ B x)
      (derivative_symmetric (hΩ.mem_nhds hx) smooth sym) (equation x hx)) hp hit

end MidpointCatalogBridge.QuarticDetection
end

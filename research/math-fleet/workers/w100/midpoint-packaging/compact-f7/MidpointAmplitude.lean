import OMAStatements.S_arxiv_2609_07551
import Mathlib
import MidpointReduction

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


section

open Set Filter Metric
open scoped Topology

namespace EuclideanMidpointRigidity

theorem left_le_right_of_stationary_support {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (htouch : ∀ x ∈ Ico a b, ∃ g : ℝ → ℝ, HasDerivAt g 0 x ∧ g x = F x ∧
      ∀ y ∈ Icc a b, g y ≤ F y) : F a ≤ F b := by
  have h := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun x ↦ -F x) (B := fun _ ↦ -F a) (B' := fun _ ↦ (0 : ℝ))
    hF.neg (le_refl _) continuousOn_const
    (fun x _ ↦ (hasDerivAt_const x _).hasDerivWithinAt) ?_
    (x := b) ⟨hab, le_refl b⟩
  · exact neg_le_neg_iff.mp h
  intro x hx r hr
  obtain ⟨g, hg, hgf, hle⟩ := htouch x hx
  have hn : HasDerivWithinAt (fun x ↦ -g x) 0 (Ioi x) x := by
    convert! hg.neg.hasDerivWithinAt (s := Ioi x) using 1
    simp
  apply Filter.Eventually.frequently
  filter_upwards [hn.limsup_slope_le' (lt_irrefl x) hr,
    self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hsl hxy hyb
  apply lt_of_le_of_lt _ hsl
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right (by rw [hgf]; linarith [hle y ⟨hx.1.trans hxy.le, hyb.le⟩])
    (sub_nonneg.mpr hxy.le)

theorem constant_of_stationary_supports {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hF : ContinuousOn F Ω)
    (htouch : ∀ x ∈ Ω, ∃ g : V → ℝ, HasFDerivAt g (0 : V →L[ℝ] ℝ) x ∧ g x = F x ∧
      ∀ y ∈ Ω, g y ≤ F y) : ∃ a : ℝ, ∀ x ∈ Ω, F x = a := by
  have along {S : Set V} (hS : Convex ℝ S) (hsub : S ⊆ Ω) {p q : V}
      (hp : p ∈ S) (hq : q ∈ S) : F p ≤ F q := by
    let z := fun t : ℝ ↦ p + t • (q-p)
    have hz (t : ℝ) : HasDerivAt z (q-p) t := by
      simpa [z] using ((hasDerivAt_id t).smul_const (q-p)).const_add p
    have hmem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ Ω := by
      apply hsub
      rw [show z t = (1-t) • p + t • q by dsimp [z]; module]
      exact hS hp hq (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hcont : ContinuousOn (F ∘ z) (Icc 0 1) :=
      hF.comp (fun t _ ↦ (hz t).continuousAt.continuousWithinAt) (fun _ ht ↦ hmem ht)
    have h := left_le_right_of_stationary_support zero_le_one hcont ?_
    · simpa [z] using h
    intro t ht
    obtain ⟨g, hg, heq, hle⟩ := htouch (z t) (hmem ⟨ht.1, ht.2.le⟩)
    refine ⟨g ∘ z, ?_, heq, fun s hs ↦ hle _ (hmem hs)⟩
    simpa using hg.comp_hasDerivAt t (hz t)
  have hder (x : V) (hx : x ∈ Ω) : HasFDerivAt F (0 : V →L[ℝ] ℝ) x := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
    apply (hasFDerivAt_const (F x) x).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact le_antisymm (along (convex_ball x r) hball hy (mem_ball_self hr))
      (along (convex_ball x r) hball (mem_ball_self hr) hy)
  exact hΩ.exists_is_const_of_fderiv_eq_zero hconn
    (fun x hx ↦ (hder x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hder x hx).fderiv)

end EuclideanMidpointRigidity
end

noncomputable section
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
open OMA.S_arxiv_2609_07551 (Space ConnectionTensor CubicSymmetric MidpointInvariant)
namespace MidpointCatalogBridge
variable {d : ℕ}

/-- On a dense set, one maximizing direction has stationary cubic evaluation in every
spatial direction. All measurements use the registered connection tensor. -/
def DenseStationaryAmplitude : Prop :=
  ∀ (d : ℕ) (Ω : Set (Space d)) (B : Space d → ConnectionTensor d),
    IsOpen Ω → IsConnected Ω → ContDiffOn ℝ ∞ B Ω →
    (∀ x ∈ Ω, CubicSymmetric (B x)) → MidpointInvariant Ω B →
    Dense {p : Ω | ∃ z ∈ closedBall (0 : Space d) 1,
      inner ℝ (B p z z) z = sSup ((fun w : Space d ↦ inner ℝ (B p w w) w) '' closedBall 0 1) ∧
      ∀ v : Space d, inner ℝ ((fderiv ℝ B p v) z z) z = 0}

private theorem closed_exists_direction {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [CompactSpace B] (f g : X × B → ℝ) (w : I → X × B → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hw : ∀ l, Continuous (w l)) :
    IsClosed {x : X | ∃ z : B, f (x,z)=g (x,z) ∧ ∀ l, w l (x,z)=0} := by
  let active := {q : X × B | f q=g q}
  let still := ⋂ l : I, {q : X × B | w l q=0}
  have h₀ : IsClosed active := isClosed_eq hf hg
  have h₁ : IsClosed still := isClosed_iInter fun l ↦ isClosed_eq (hw l) continuous_const
  have heq : {x : X | ∃ z : B, f (x,z)=g (x,z) ∧ ∀ l, w l (x,z)=0} =
      Prod.fst '' (active ∩ still) := by
    ext x
    constructor
    · rintro ⟨z,hz,hs⟩
      exact ⟨(x,z),⟨hz,mem_iInter.mpr hs⟩,rfl⟩
    · rintro ⟨⟨x,z⟩,⟨hz,hs⟩,rfl⟩
      change (x,z) ∈ (⋂ l : I, {q : X × B | w l q=0}) at hs
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at hs
      exact ⟨z,hz,hs⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (h₀.inter h₁)


private def tensorProfile (z : Space d) : ConnectionTensor d →L[ℝ] ℝ :=
  (innerSL ℝ z).comp ((ContinuousLinearMap.apply ℝ (Space d) z).comp
    (ContinuousLinearMap.apply ℝ (Space d →L[ℝ] Space d) z))

private theorem tensorProfile_apply (z : Space d) (c : ConnectionTensor d) :
    tensorProfile z c = inner ℝ (c z z) z := by
  change inner ℝ z (c z z) = _
  exact real_inner_comm _ _

private def tensorAmplitude (c : ConnectionTensor d) : ℝ :=
  sSup ((fun z : Space d ↦ inner ℝ (c z z) z) '' closedBall 0 1)

private theorem continuous_diagonal :
    Continuous (fun q : ConnectionTensor d × Space d ↦ inner ℝ (q.1 q.2 q.2) q.2) := by
  have h : Continuous (fun q : ConnectionTensor d × Space d ↦ q.1) := continuous_fst
  exact ((h.clm_apply continuous_snd).clm_apply continuous_snd).inner continuous_snd

private theorem continuous_tensorAmplitude : Continuous (tensorAmplitude (d := d)) :=
  (isCompact_closedBall (0 : Space d) 1).continuous_sSup continuous_diagonal

private theorem diagonal_le_amplitude (c : ConnectionTensor d) {z : Space d} (hz : z ∈ closedBall 0 1) :
    inner ℝ (c z z) z ≤ tensorAmplitude c := by
  have h : ∃ w ∈ closedBall (0 : Space d) 1, tensorAmplitude c = inner ℝ (c w w) w ∧
      ∀ v ∈ closedBall (0 : Space d) 1, inner ℝ (c v v) v ≤ inner ℝ (c w w) w := by
    apply (isCompact_closedBall (0 : Space d) 1).exists_sSup_image_eq_and_ge ⟨0, mem_closedBall_self zero_le_one⟩
    exact (continuous_diagonal.comp (Continuous.prodMk_right c)).continuousOn
  obtain ⟨w, _, hw, le⟩ := h
  exact (le z hz).trans_eq hw.symm

private theorem zero_tensor_of_zero_amplitude (c : ConnectionTensor d) (sym : CubicSymmetric c)
    (height : tensorAmplitude c = 0) : c = 0 := by
  have unit (z : Space d) (hz : ‖z‖ ≤ 1) : inner ℝ (c z z) z = 0 := by
    have hp := diagonal_le_amplitude c (z := z) (by simpa [mem_closedBall, dist_zero_right] using hz)
    have hn := diagonal_le_amplitude c (z := -z) (by simpa [mem_closedBall, dist_zero_right] using hz)
    rw [height] at hp hn
    have nonnegative : -inner ℝ (c z z) z ≤ 0 := by simpa using hn
    linarith
  have diagonal (z : Space d) : inner ℝ (c z z) z = 0 := by
    by_cases hzero : z = 0
    · simp [hzero]
    let r := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hzero
    let e := r⁻¹ • z
    have he : ‖e‖ ≤ 1 := by
      change ‖r⁻¹ • z‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (inv_mul_cancel₀ hr.ne').le
    have back : z = r • e := by simp [e, smul_smul, hr.ne']
    calc
      inner ℝ (c z z) z = inner ℝ (c (r • e) (r • e)) (r • e) :=
        congrArg (fun y : Space d ↦ inner ℝ (c y y) y) back
      _ = 0 := by simp [map_smul, real_inner_smul_left, real_inner_smul_right, unit e he]
  ext u v : 2
  apply ext_inner_right ℝ
  intro w
  change inner ℝ (c u v) w = inner ℝ 0 w
  rw [inner_zero_left]
  have triple := diagonal (u+v+w)
  have uv := diagonal (u+v)
  have uw := diagonal (u+w)
  have vw := diagonal (v+w)
  simp only [map_add, ContinuousLinearMap.add_apply, inner_add_left, inner_add_right] at triple uv uw vw
  linarith only [triple, uv, uw, vw, diagonal u, diagonal v, diagonal w,
    (sym u v w).1, (sym u v w).2, (sym v u w).2, (sym u w v).1, (sym v w u).1]

private def rawStationary (B : Space d → ConnectionTensor d) (p : Space d) : Prop :=
  ∃ z ∈ closedBall (0 : Space d) 1, inner ℝ (B p z z) z = tensorAmplitude (B p) ∧
    ∀ l : Space d, inner ℝ ((fderiv ℝ B p l) z z) z = 0

private theorem continuous_first_direction {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : Set V} {F : V → W} (hΩ : IsOpen Ω) (smooth : ContDiffOn ℝ ∞ F Ω) (v : V) :
    Continuous (fun x : Ω ↦ fderiv ℝ F x v) :=
  ((smooth.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const).domRestrict

private theorem isClosed_rawStationary {Ω : Set (Space d)} {B : Space d → ConnectionTensor d}
    (hΩ : IsOpen Ω) (hB : ContDiffOn ℝ ∞ B Ω) : IsClosed {p : Ω | rawStationary B p} := by
  let T := closedBall (0 : Space d) 1
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Space d) 1)
  let f := fun q : Ω × T ↦ B (q.1 : Space d)
  let j := fun q : Ω × T ↦ fderiv ℝ B (q.1 : Space d)
  let z := fun q : Ω × T ↦ (q.2 : Space d)
  have hf : Continuous f := hB.continuousOn.domRestrict.comp continuous_fst
  have hz : Continuous z := continuous_subtype_val.comp continuous_snd
  have hw (l : Space d) : Continuous (fun q ↦ inner ℝ (j q l (z q) (z q)) (z q)) :=
    ((((continuous_first_direction hΩ hB l).comp continuous_fst).clm_apply hz).clm_apply hz).inner hz
  have h := closed_exists_direction (fun q ↦ inner ℝ (f q (z q) (z q)) (z q))
    (fun q ↦ tensorAmplitude (f q)) (fun l q ↦ inner ℝ (j q l (z q) (z q)) (z q))
    (((hf.clm_apply hz).clm_apply hz).inner hz) (continuous_tensorAmplitude.comp hf) hw
  convert h using 1
  apply Set.ext
  intro y
  constructor
  · rintro ⟨v,hv,hm,hs⟩
    exact ⟨⟨v,hv⟩,hm,hs⟩
  · rintro ⟨v,hm,hs⟩
    exact ⟨v,v.property,hm,hs⟩

theorem amplitude_dichotomy_of_dense_stationary :
    DenseStationaryAmplitude → OMA.R_arxiv_2609_07551_R1.H1 := by
  intro stationary d Ω B hΩ conn hB sym midpoint
  have dense : Dense {p : Ω | rawStationary B p} := stationary d Ω B hΩ conn hB sym midpoint
  have hall := (isClosed_rawStationary hΩ hB).closure_eq.symm.trans dense.closure_eq
  have common : ∃ a : ℝ, ∀ p ∈ Ω, tensorAmplitude (B p) = a := by
    apply EuclideanMidpointRigidity.constant_of_stationary_supports hΩ conn.isPreconnected
      (continuous_tensorAmplitude.comp_continuousOn hB.continuousOn)
    intro p hp
    obtain ⟨z,hz,touch,still⟩ : rawStationary B p := by
      change (⟨p,hp⟩ : Ω) ∈ {q : Ω | rawStationary B q}
      rw [hall]
      trivial
    let L := tensorProfile z
    have rate := L.hasFDerivAt.comp p ((hB.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have zero : L.comp (fderiv ℝ B p) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simpa only [L, ContinuousLinearMap.comp_apply, tensorProfile_apply, ContinuousLinearMap.zero_apply] using still v
    refine ⟨fun q ↦ L (B q), ?_, (tensorProfile_apply z (B p)).trans touch, ?_⟩
    · rwa [zero] at rate
    · intro q _
      exact (tensorProfile_apply z (B q)).le.trans (diagonal_le_amplitude (B q) hz)
  obtain ⟨a, level⟩ := common
  by_cases positive : 0 < a
  · exact Or.inr ⟨a,positive,level⟩
  · apply Or.inl
    intro x hx
    have hnonneg := diagonal_le_amplitude (B x) (z := (0 : Space d)) (mem_closedBall_self zero_le_one)
    have hz : tensorAmplitude (B x) = 0 := le_antisymm
      ((level x hx).le.trans (le_of_not_gt positive)) (by simpa using hnonneg)
    exact zero_tensor_of_zero_amplitude (B x) (sym x hx) hz

#print axioms amplitude_dichotomy_of_dense_stationary
end MidpointCatalogBridge
end

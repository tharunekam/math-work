import OmaData
import C2Representative
import EuclideanMidpointRigidity.GeodesicBVP
import Mathlib

noncomputable section
open Set Metric EuclideanMidpointRigidity
open scoped ContDiff InnerProductSpace

namespace OMA.S_arxiv_2609_07551

variable {d : ℕ}
local notation "E" => Space d
local notation "T" => EuclideanMidpointRigidity.Cubic d

/-- A canonical short branch may be chosen with its entire phase radius below
any prescribed threshold. Adapted from Jones, `exists_canonical_local_midpoint`, MIT. -/
private theorem canonical_below {Ω : Set E} {C : E → T} {p : E}
    (hΩ : IsOpen Ω) (hp : p ∈ Ω) (hC : ContDiffAt ℝ 1 C p)
    (σ η : ℝ) (hη : 0 < η) :
    ∃ r W A, r ≤ η ∧ IsCanonicalLocalMidpoint Ω C σ p r W A := by
  classical
  obtain ⟨β,hβ,hβΩ⟩ := Metric.isOpen_iff.mp hΩ p hp
  obtain ⟨r,hr,hrmin,δ,hδ,hsol⟩ :=
    exists_unique_short_geodesic hC σ (min β η) (lt_min hβ hη)
  let W : Set (E × E) := ball p δ ×ˢ ball p δ
  let A : E → E → E := fun P Q =>
    if h : (P,Q) ∈ W then (Classical.choose (hsol P Q h.1 h.2)) (1/2) else 0
  refine ⟨r, W, A, hrmin.trans (min_le_right _ _), hr, ?_,
    isOpen_ball.prod isOpen_ball, ⟨mem_ball_self hδ,mem_ball_self hδ⟩, ?_⟩
  · exact fun x hx => hβΩ (ball_subset_ball (hrmin.trans (min_le_left _ _)) hx)
  · intro P Q hPQ
    let sol := hsol P Q hPQ.1 hPQ.2
    refine ⟨Classical.choose sol, Classical.choose (Classical.choose_spec sol),
      (Classical.choose_spec (Classical.choose_spec sol)).1, ?_,
      (Classical.choose_spec (Classical.choose_spec sol)).2⟩
    simp only [A, dite_eq_left hPQ]

private theorem restrict_canonical {Ω : Set E} {C : E → T} {σ r : ℝ} {p : E}
    {W U : Set (E × E)} {A : E → E → E} (h : IsCanonicalLocalMidpoint Ω C σ p r W A)
    (hU : IsOpen U) (hpp : (p,p) ∈ U) (hsub : U ⊆ W) :
    IsCanonicalLocalMidpoint Ω C σ p r U A :=
  ⟨h.1, h.2.1, hU, hpp, fun P Q hPQ => h.2.2.2.2 P Q (hsub hPQ)⟩

/-- Use a globally C² representative of the short geodesic. The Jones
segment predicate alone does not impose ambient C² data outside its endpoints. -/
private theorem oma_representative {Ω : Set E} {C : E → T}
    {F : E → ConnectionTensor d} {σ r : ℝ} {p P Q : E} {γ v : ℝ → E}
    (hC : ContinuousOn C Ω) (htensor : ∀ x ∈ Ω, ∀ a b : E,
      F x a b = σ • EuclideanMidpointRigidity.K (C x) a b)
    (hrΩ : ball p r ⊆ Ω) (hg : IsShortGeodesic C σ p r P Q γ v) :
    ∃ η, Geodesic Ω F η ∧ η 0 = P ∧ η 1 = Q ∧ η (1 / 2) = γ (1 / 2) ∧
      ‖deriv η 0‖ < r := by
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) Ω := fun t ht =>
    hrΩ (by simpa only [mem_ball, dist_eq_norm] using (hg.2.2.2 t ht).1)
  obtain ⟨η,w,hη,hD,hs,he⟩ := exists_contDiff_representative hC hmaps hg.1
  have hderiv : deriv η = w := funext fun t => (hD t).deriv
  have hmaps' : MapsTo η (Icc (0 : ℝ) 1) Ω := fun t ht =>
    (he t ht).1.symm ▸ hmaps ht
  refine ⟨η, ⟨hmaps', fun _ _ => hη.contDiffAt, ?_⟩,
    (he 0 (by norm_num)).1.trans hg.2.1, (he 1 (by norm_num)).1.trans hg.2.2.1,
    (he (1/2) (by norm_num)).1, ?_⟩
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    rw [hderiv, (hs.2 t ht').deriv, htensor _ (hmaps' ht'), neg_smul]
    exact neg_add_cancel _
  · rw [hderiv, (he 0 (by norm_num)).2]
    exact (hg.2.2.2 0 (by norm_num)).2

/-- Translate the exact registered midpoint assumption to Jones's canonical germs. -/
theorem canonical_invariance_of_oma {Ω : Set E} {C : E → T} {F : E → ConnectionTensor d}
    (hΩ : IsOpen Ω) (hC : ContDiffOn ℝ ∞ C Ω)
    (hval : ∀ x ∈ Ω, (C x).val = F x) (hm : MidpointInvariant Ω F) :
    LocalMidpointInvariance Ω C := by
  intro p hp
  obtain ⟨δ,r,hδ,hr,hmid⟩ := hm p hp
  have hdiff : ContDiffAt ℝ 1 C p := ((hC p hp).contDiffAt (hΩ.mem_nhds hp)).of_le (by simp)
  obtain ⟨rp,Wp,Ap,hrp,hpC⟩ := canonical_below hΩ hp hdiff 1 (min δ r) (lt_min hδ hr)
  obtain ⟨rm,Wm,Am,hrm,hmC⟩ := canonical_below hΩ hp hdiff (-1) (min δ r) (lt_min hδ hr)
  have hW : IsOpen (Wp ∩ Wm) := hpC.2.2.1.inter hmC.2.2.1
  have hpp : (p,p) ∈ Wp ∩ Wm := ⟨hpC.2.2.2.1, hmC.2.2.2.1⟩
  refine ⟨rp,rm,Wp ∩ Wm,Ap,Am,restrict_canonical hpC hW hpp inter_subset_left,
    restrict_canonical hmC hW hpp inter_subset_right, ?_⟩
  intro P Q hPQ
  obtain ⟨γ,v,hg,ha,_⟩ := hpC.2.2.2.2 P Q hPQ.1
  obtain ⟨ζ,u,hz,hb,_⟩ := hmC.2.2.2.2 P Q hPQ.2
  have hplus : ∀ x ∈ Ω, ∀ a b : E, F x a b = (1 : ℝ) • EuclideanMidpointRigidity.K (C x) a b := by
    intro x hx a b
    simp only [one_smul, EuclideanMidpointRigidity.K, hval x hx]
  have hminus : ∀ x ∈ Ω, ∀ a b : E, (-F) x a b = (-1 : ℝ) • EuclideanMidpointRigidity.K (C x) a b := by
    intro x hx a b
    simp only [Pi.neg_apply, ContinuousLinearMap.neg_apply, neg_one_smul,
      EuclideanMidpointRigidity.K, hval x hx]
  obtain ⟨γ',hg',hg0,hg1,hgh,hgv⟩ := oma_representative hC.continuousOn hplus hpC.2.1 hg
  obtain ⟨ζ',hz',hz0,hz1,hzh,hzv⟩ := oma_representative hC.continuousOn hminus hmC.2.1 hz
  have hP : γ' 0 ∈ ball p δ := by
    rw [hg0, ← hg.2.1]
    apply ball_subset_ball (hrp.trans (min_le_left _ _))
    simpa only [mem_ball, dist_eq_norm] using (hg.2.2.2 0 (by norm_num)).1
  have he := hmid γ' ζ' hg' hz' hP (hg0.trans hz0.symm) (hg1.trans hz1.symm)
    (hgv.trans_le (hrp.trans (min_le_right _ _))) (hzv.trans_le (hrm.trans (min_le_right _ _)))
  rw [hgh,hzh,hg0,hg1] at he
  exact (congrArg₂ (· + ·) ha hb).trans he

end OMA.S_arxiv_2609_07551

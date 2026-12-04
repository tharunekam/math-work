import Mathlib

noncomputable section
open Set Metric
namespace WastlundPolynomialDiskContinuation

private theorem closed_exists {T K : Type*} [TopologicalSpace T] [TopologicalSpace K]
    [CompactSpace K] (s : Set (T × K)) (hs : IsClosed s) :
    IsClosed {t : T | ∃ w : K, (t,w) ∈ s} := by
  have e : {t : T | ∃ w : K, (t,w) ∈ s} = Prod.fst '' s := by
    ext t
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨(t,w),hw,rfl⟩
    · rintro ⟨⟨t,w⟩,hw,rfl⟩
      exact ⟨w,hw⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace s hs

/-- A holomorphic function without zeros on a closed disk attains its
minimum modulus on the boundary. -/
theorem boundary_min {c : ℂ} {R : ℝ} (hR : 0 < R) (f : ℂ → ℂ)
    (hf : DiffContOnCl ℂ f (ball c R))
    (hn : ∀ z ∈ closedBall c R, f z ≠ 0) (z : ℂ) (hz : z ∈ closedBall c R) :
    ∃ w ∈ sphere c R, ‖f w‖ ≤ ‖f z‖ := by
  have hi := hf.inv (fun x hx => hn x (closure_ball_subset_closedBall hx))
  obtain ⟨w,hw,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_ball (x:=c) (r:=R)) ⟨c,mem_ball_self hR⟩ hi
  have hws : w ∈ sphere c R := frontier_ball_subset_sphere hw
  have hzc : z ∈ closure (ball c R) := by rwa [closure_ball c hR.ne']
  have he : ‖(f z)⁻¹‖ ≤ ‖(f w)⁻¹‖ := hm hzc
  rw [norm_inv,norm_inv] at he
  exact ⟨w,hws,(inv_le_inv₀ (norm_pos_iff.mpr (hn z hz))
    (norm_pos_iff.mpr (hn w (sphere_subset_closedBall hws)))).mp he⟩

/-- A continuous family, holomorphic on the open disk, with a zero-free
boundary is zero-free throughout the closed disk if one parameter is.
No bound on the number of zeros or behavior of the leading coefficient is needed. -/
theorem analytic {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {c : ℂ} {R : ℝ} (hR : 0 < R) (F : T → ℂ → ℂ)
    (hc : Continuous (fun p : T × ℂ => F p.1 p.2))
    (hd : ∀ t, DiffContOnCl ℂ (F t) (ball c R))
    (hb : ∀ t w, w ∈ sphere c R → F t w ≠ 0)
    (t₀ : T) (h₀ : ∀ z ∈ closedBall c R, F t₀ z ≠ 0) :
    ∀ t z, z ∈ closedBall c R → F t z ≠ 0 := by
  classical
  let D := ↥(closedBall c R)
  let S := ↥(sphere c R)
  let G : Set T := {t | ∀ z : D, F t z ≠ 0}
  have hopen : IsOpen G := by
    have hbad := closed_exists {q : T × D | F q.1 q.2 = 0}
      (isClosed_eq (hc.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))) continuous_const)
    have he : G = {t : T | ∃ z : D, F t z = 0}ᶜ := by
      ext t
      simp [G]
    rw [he]
    exact hbad.isOpen_compl
  have hpoint (z : D) : IsClosed {t : T | ∃ w : S, ‖F t w‖ ≤ ‖F t z‖} := by
    apply closed_exists {q : T × S | ‖F q.1 q.2‖ ≤ ‖F q.1 z‖}
    exact isClosed_le (hc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).norm
      (hc.comp (continuous_fst.prodMk continuous_const)).norm
  have heq : G = ⋂ z : D, {t : T | ∃ w : S, ‖F t w‖ ≤ ‖F t z‖} := by
    ext t
    rw [mem_iInter]
    constructor
    · intro ht z
      obtain ⟨w,hw,hle⟩ := boundary_min hR (F t) (hd t)
        (fun x hx => ht ⟨x,hx⟩) z z.property
      exact ⟨⟨w,hw⟩,hle⟩
    · intro h z hz
      obtain ⟨w,hw⟩ := h z
      rw [hz,norm_zero] at hw
      exact (norm_pos_iff.mpr (hb t w w.property)).not_ge hw
  have hclosed : IsClosed G := by
    rw [heq]
    exact isClosed_iInter hpoint
  have huniv : G = univ := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨t₀,fun z => h₀ z z.property⟩
  intro t z hz
  have ht : t ∈ G := by rw [huniv]; exact mem_univ t
  exact ht ⟨z,hz⟩

/-- Polynomial family specialization, with joint continuity of evaluation. -/
theorem polynomial {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {c : ℂ} {R : ℝ} (hR : 0 < R) (P : T → Polynomial ℂ)
    (hc : Continuous (fun p : T × ℂ => (P p.1).eval p.2))
    (hb : ∀ t w, w ∈ sphere c R → (P t).eval w ≠ 0)
    (t₀ : T) (h₀ : ∀ z ∈ closedBall c R, (P t₀).eval z ≠ 0) :
    ∀ t z, z ∈ closedBall c R → (P t).eval z ≠ 0 :=
  analytic hR (fun t z => (P t).eval z) hc
    (fun t => (P t).differentiable.diffContOnCl) hb t₀ h₀

/-- Direct unit-disk statement for an interval of real parameters,
using the left endpoint as the anchor. -/
theorem unit_interval {a b : ℝ} (hab : a ≤ b) (P : Icc a b → Polynomial ℂ)
    (hc : Continuous (fun p : Icc a b × ℂ => (P p.1).eval p.2))
    (hb : ∀ t w, ‖w‖ = 1 → (P t).eval w ≠ 0)
    (h₀ : ∀ z, ‖z‖ ≤ 1 → (P ⟨a,le_rfl,hab⟩).eval z ≠ 0) :
    ∀ t z, ‖z‖ ≤ 1 → (P t).eval z ≠ 0 := by
  letI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have h := polynomial (c:=0) (R:=1) zero_lt_one P hc
    (fun t w hw => hb t w (by simpa [Metric.mem_sphere] using hw))
    ⟨a,le_rfl,hab⟩ (fun z hz => h₀ z (by simpa [Metric.mem_closedBall] using hz))
  exact fun t z hz => h t z (by simpa [Metric.mem_closedBall] using hz)

end WastlundPolynomialDiskContinuation

import Mathlib

open Set Metric
open scoped Classical

namespace W57.GenericDiameterBoundary

/-- Every nonzero direction reaches the boundary of a finite intersection of
equal-radius disks if zero lies strictly inside them all. -/
theorem exists_exit_on_ray {C : Finset ℂ} (hC : C.Nonempty) {D : ℝ}
    (hstart : ∀ c ∈ C, dist 0 c < D) {v : ℂ} (hv : v ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ c ∈ C, dist (s • v) c ≤ D) ∧ ∃ c ∈ C, dist (s • v) c = D := by
  classical
  obtain ⟨c₀,h₀⟩ := hC
  have hD : 0 < D := lt_of_le_of_lt dist_nonneg (hstart c₀ h₀)
  let move (s : ℝ) := (max s 0) • v
  have hcont : Continuous move := by dsimp [move]; fun_prop
  let K : Set ℝ := ⋂ c : ↥C, (move ⁻¹' closedBall (c:ℂ) D)
  let U : Set ℝ := ⋂ c : ↥C, (move ⁻¹' ball (c:ℂ) D)
  have hK : IsClosed K := isClosed_iInter fun _ => isClosed_closedBall.preimage hcont
  have hU : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_ball.preimage hcont
  have weak (s : ℝ) : s ∈ K ↔ ∀ c ∈ C, dist (move s) c ≤ D := by
    constructor
    · intro h c hc
      exact mem_closedBall.mp (mem_iInter.mp h ⟨c,hc⟩)
    · intro h
      exact mem_iInter.mpr fun c => mem_closedBall.mpr (h c c.property)
  have strict (s : ℝ) : s ∈ U ↔ ∀ c ∈ C, dist (move s) c < D := by
    constructor
    · intro h c hc
      exact mem_ball.mp (mem_iInter.mp h ⟨c,hc⟩)
    · intro h
      exact mem_iInter.mpr fun c => mem_ball.mpr (h c c.property)
  by_contra hnone
  have he : K = U := by
    ext s
    rw [weak,strict]
    constructor
    · intro h c hc
      apply lt_of_le_of_ne (h c hc)
      intro heq
      by_cases hs : 0 < s
      · apply hnone
        refine ⟨s,hs,?_,c,hc,?_⟩
        · simpa [move,max_eq_left hs.le] using h
        · simpa [move,max_eq_left hs.le] using heq
      · have hz : move s = 0 := by simp [move,max_eq_right (le_of_not_gt hs)]
        exact (hstart c hc).ne (hz ▸ heq)
    · intro h c hc; exact (h c hc).le
  have hcl : IsClopen K := ⟨hK,he ▸ hU⟩
  have hzero : (0:ℝ) ∈ K := (weak 0).mpr fun c hc => by simpa [move] using (hstart c hc).le
  have hall := hcl.eq_univ ⟨0,hzero⟩
  let s := (D+‖c₀‖+1)/‖v‖
  have hs : 0 < s := div_pos (by positivity) (norm_pos_iff.mpr hv)
  have hnorm : ‖move s‖ = D+‖c₀‖+1 := by
    rw [show move s = s • v by simp [move,max_eq_left hs.le],norm_smul,Real.norm_of_nonneg hs.le]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)
  have hlast := (weak s).mp (hall ▸ Set.mem_univ s) c₀ h₀
  have ht := dist_triangle (move s) c₀ 0
  rw [dist_zero_right,dist_zero_right,hnorm] at ht
  linarith only [ht,hlast]

/-- The upper-bound boundary contains a displacement outside any finite
exceptional set. -/
theorem exists_boundary_outside {C : Finset ℂ} (hC : C.Nonempty) {D : ℝ}
    (hstart : ∀ c ∈ C, dist 0 c < D) (E : Finset ℂ) :
    ∃ t : ℂ, t ∉ E ∧ (∀ c ∈ C, dist t c ≤ D) ∧ ∃ c ∈ C, dist t c = D := by
  classical
  let slope (t : ℂ) := t.im / t.re
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (E.image slope)
  let v : ℂ := ⟨1,a⟩
  have hv : v ≠ 0 := by intro he; have hr := congrArg Complex.re he; norm_num [v] at hr
  obtain ⟨s,hs,hu,hd⟩ := exists_exit_on_ray hC hstart hv
  refine ⟨s • v,?_,hu,hd⟩
  intro he
  have hz : slope (s • v) = a := by
    simp [slope,v,Complex.real_smul,Complex.mul_re,Complex.mul_im,hs.ne']
  exact ha (hz ▸ Finset.mem_image_of_mem slope he)

#print axioms exists_boundary_outside
#print axioms exists_exit_on_ray

end W57.GenericDiameterBoundary

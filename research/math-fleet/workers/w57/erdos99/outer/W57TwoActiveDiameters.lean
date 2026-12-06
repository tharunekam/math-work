import Mathlib

open Set Metric
open scoped Classical

namespace W57.TwoActiveDiameters

/-- If all upper constraints except one are strict at q, the nearest-point
property at q holds even after discarding those other constraints. -/
private theorem other_active {C : Finset ℂ} {D : ℝ} {c q : ℂ}
    (hq : ∀ d ∈ C, dist q d ≤ D)
    (hmin : ∀ t : ℂ, (∀ d ∈ C, dist t d ≤ D) → dist q c ≤ dist t c)
    (hunit : 1 ≤ dist q c) (hD : 0 ≤ D)
    (hclose : ∀ d ∈ C, dist c d < D+1) {d : ℂ} (hd : d ∈ C) :
    ∃ e ∈ C, e ≠ d ∧ dist q e = D := by
  classical
  by_contra! hn
  let U : Set ℂ := ⋂ e : ↥(C.erase d), ball (e:ℂ) D
  have ho : IsOpen U := isOpen_iInter_of_finite fun _ => isOpen_ball
  have hqU : q ∈ U := by
    apply mem_iInter.mpr
    intro e
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp e.property
    exact mem_ball.mpr (lt_of_le_of_ne (hq e hm) (hn e hm hne))
  have hnd : ¬ Disjoint (ball c 1) (closedBall d D) := by
    intro hh
    have hle := (disjoint_ball_closedBall_iff zero_lt_one hD).mp hh
    linarith only [hle,hclose d hd]
  obtain ⟨b,hbc,hbd⟩ := Set.not_disjoint_iff.mp hnd
  have hbq : b ≠ q := by intro he; exact (not_lt_of_ge hunit) (he ▸ mem_ball.mp hbc)
  let move (s : ℝ) := (1-s) • q + s • b
  have hcont : Continuous move := by dsimp [move]; fun_prop
  have hzero : (0:ℝ) ∈ move ⁻¹' U := by simpa [move] using hqU
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp (ho.preimage hcont) 0 hzero
  let s := min (r/2) (1/2)
  have hs : 0 < s := lt_min (half_pos hr) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsr : s < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmU : move s ∈ U := hrU (by simpa [mem_ball,Real.dist_eq,abs_of_pos hs] using hsr)
  have hmK : ∀ e ∈ C, dist (move s) e ≤ D := by
    intro e he
    by_cases hed : e = d
    · subst e
      exact (convex_closedBall d D) (mem_closedBall.mpr (hq d hd)) hbd
        (sub_nonneg.mpr hs1.le) hs.le (by ring)
    · exact (mem_ball.mp (mem_iInter.mp hmU ⟨e,Finset.mem_erase.mpr ⟨hed,he⟩⟩)).le
  have hnear : dist (move s) c < dist q c :=
    combo_mem_ball_of_ne (mem_closedBall.mpr le_rfl)
      (mem_closedBall.mpr ((mem_ball.mp hbc).le.trans hunit))
      hbq.symm (sub_pos.mpr hs1) hs (by ring)
  exact (not_lt_of_ge (hmin _ hmK)) hnear

/-- Either a single diameter disk misses the open unit disk about c, or a nearby
feasible translation has two distinct simultaneously active cross diameters. -/
theorem exists_far_or_two_active {C : Finset ℂ} {D : ℝ}
    (hstart : ∀ d ∈ C, 1 < ‖d‖ ∧ ‖d‖ ≤ D)
    (hgap : ∀ t : ℂ, (∀ d ∈ C, dist t d ≤ D) → ∀ c ∈ C, 1 ≤ dist t c)
    {c : ℂ} (hc : c ∈ C) :
    (∃ d ∈ C, D+1 ≤ dist c d ∧ D-(‖c‖-1) ≤ ‖d‖) ∨
    ∃ q : ℂ, (∀ d ∈ C, dist q d ≤ D) ∧ (∀ d ∈ C, 1 ≤ dist q d) ∧
      ‖q‖^2 ≤ ‖c‖^2-1 ∧ ∃ d₁ ∈ C, ∃ d₂ ∈ C, d₁ ≠ d₂ ∧
        dist q d₁ = D ∧ dist q d₂ = D ∧
        D-‖q‖ ≤ ‖d₁‖ ∧ D-‖q‖ ≤ ‖d₂‖ := by
  classical
  by_cases hfar : ∃ d ∈ C, D+1 ≤ dist c d
  · obtain ⟨d,hd,h⟩ := hfar
    refine Or.inl ⟨d,hd,h,?_⟩
    have ht := dist_triangle c 0 d
    rw [dist_zero_right,dist_zero_left] at ht
    linarith
  push_neg at hfar
  right
  let K : Set ℂ := ⋂ d : ↥C, closedBall (d:ℂ) D
  have hK (t : ℂ) : t ∈ K ↔ ∀ d ∈ C, dist t d ≤ D := by
    constructor
    · intro ht d hd; exact mem_closedBall.mp (mem_iInter.mp ht ⟨d,hd⟩)
    · intro h; exact mem_iInter.mpr fun d => mem_closedBall.mpr (h d d.property)
  have h0 : 0 ∈ K := (hK _).mpr (fun d hd => by simpa using (hstart d hd).2)
  have hcls : IsClosed K := isClosed_iInter fun _ => isClosed_closedBall
  have hcv : Convex ℝ K := convex_iInter fun _ => convex_closedBall _ _
  obtain ⟨q,hq,hproj⟩ := exists_norm_eq_iInf_of_complete_convex ⟨0,h0⟩ hcls.isComplete hcv c
  have hqK := (hK q).mp hq
  have hlow := hgap q hqK c hc
  have hmin (t : ℂ) (ht : ∀ d ∈ C, dist t d ≤ D) : dist q c ≤ dist t c := by
    rw [dist_comm q c,dist_comm t c,dist_eq_norm,dist_eq_norm,hproj]
    have hbd : BddBelow (Set.range (fun w : ↥K => ‖c-(w:ℂ)‖)) := ⟨0,Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩
    exact ciInf_le hbd (⟨t,(hK t).mpr ht⟩ : ↥K)
  have hi := (norm_eq_iInf_iff_real_inner_le_zero hcv hq).mp hproj 0 h0
  simp only [zero_sub,inner_neg_right,inner_sub_left,real_inner_self_eq_norm_sq] at hi
  have hdist : 1 ≤ ‖c-q‖ := by simpa only [← dist_eq_norm,dist_comm c q] using hlow
  have hs := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mpr hdist
  have hsmall : ‖q‖^2 ≤ ‖c‖^2-1 := by nlinarith only [hi,norm_sub_sq_real c q,hs]
  have hD := (norm_nonneg c).trans (hstart c hc).2
  have another {d : ℂ} (hd : d ∈ C) := other_active hqK hmin hlow hD hfar hd
  obtain ⟨d₁,h₁,_,ha⟩ := another hc
  obtain ⟨d₂,h₂,hne,hb⟩ := another h₁
  have bound {d : ℂ} (h : dist q d = D) : D-‖q‖ ≤ ‖d‖ := by
    have ht := dist_triangle q 0 d
    rw [dist_zero_right,dist_zero_left,h] at ht
    linarith only [ht]
  exact ⟨q,hqK,hgap q hqK,hsmall,d₁,h₁,d₂,h₂,hne.symm,ha,hb,bound ha,bound hb⟩

#print axioms exists_far_or_two_active

end W57.TwoActiveDiameters

import W57CoordinateBend

open Filter Metric Set
open scoped Topology Classical

namespace W57.CoordinateBend

/-- A uniformly normalized genuine competitor for any finite configuration presented in
integer direction coordinates with axial unit contacts and axial diameter pairs. -/
theorem competitor {m : ℕ} (u : Fin m → ℂ) (hu : ∀ i, ‖u i‖=1)
    {ι : Type*} [Fintype ι] (a : ι → Fin m → ℤ) {D : ℕ} (hD : 1<D)
    (hpair : ∀ i j, i≠j →
      1 ≤ Complex.normSq (place u (a i) 0-place u (a j) 0) ∧
      Complex.normSq (place u (a i) 0-place u (a j) 0) ≤ (D:ℝ)^2)
    (hunit : ∀ i j, Complex.normSq (place u (a i) 0-place u (a j) 0)=1 → Axial (a i) (a j) 1)
    (hdiam : ∀ i j, Complex.normSq (place u (a i) 0-place u (a j) 0)=(D:ℝ)^2 → Axial (a i) (a j) D) :
    ∃ Q : ι → ℂ, (∀ i j, i≠j → 1≤dist (Q i) (Q j) ∧ dist (Q i) (Q j)<(D:ℝ)) ∧
      ∀ i j, Axial (a i) (a j) 1 → dist (Q i) (Q j)=1 := by
  classical
  let f (i j : ι) (t : ℝ) := Complex.normSq (place u (a i) t-place u (a j) t)
  have cf (i j : ι) : Continuous (f i j) := by unfold f place; fun_prop
  have c₁ : Continuous (fun t : ℝ => 1+t^2) := by fun_prop
  have c₂ : Continuous (fun t : ℝ => (D:ℝ)^2*(1+t^2)) := by fun_prop
  have E : ∀ᶠ t : ℝ in 𝓝 0, ∀ i j : ι, i≠j → t≠0 →
      1+t^2 ≤ f i j t ∧ f i j t < (D:ℝ)^2*(1+t^2) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases he : i=j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have ⟨hl,hr⟩ := hpair i j he
    have left : ∀ᶠ t : ℝ in 𝓝 0, 1+t^2 ≤ f i j t := by
      rcases hl.lt_or_eq with h|h
      · have h₀ : (1+(0:ℝ)^2)<f i j 0 := by simpa [f] using h
        exact (c₁.continuousAt.eventually_lt (cf i j).continuousAt h₀).mono fun _ e => e.le
      · exact Eventually.of_forall fun t => (unit_sq u hu (hunit i j h.symm) t).ge
    have right : ∀ᶠ t : ℝ in 𝓝 0, t≠0 → f i j t < (D:ℝ)^2*(1+t^2) := by
      rcases hr.lt_or_eq with h|h
      · have h₀ : f i j 0 < (D:ℝ)^2*(1+(0:ℝ)^2) := by simpa [f] using h
        exact ((cf i j).continuousAt.eventually_lt c₂.continuousAt h₀).mono fun _ e _ => e
      · exact Eventually.of_forall fun _ ht => axial_sq_lt u hu hD (hdiam i j h) ht
    filter_upwards [left,right] with t hl hr
    exact fun _ ht => ⟨hl,hr ht⟩
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp E
  let t := r/2
  have ht : 0<t := by dsimp [t]; positivity
  have hballt : dist t (0:ℝ)<r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht]; dsimp [t]; linarith
  let den := Real.sqrt (1+t^2)
  have hden : 0<den := by dsimp [den]; positivity
  have hden2 : den^2=1+t^2 := Real.sq_sqrt (by positivity)
  let Q (i : ι) := place u (a i) t / (den:ℂ)
  have formula (i j : ι) : dist (Q i) (Q j)^2 = f i j t/den^2 := by
    rw [dist_eq_norm,Complex.sq_norm]
    change Complex.normSq (place u (a i) t/(den:ℂ)-place u (a j) t/(den:ℂ))=_
    rw [←sub_div,Complex.normSq_div,Complex.normSq_ofReal]
    simp only [pow_two]
    rfl
  refine ⟨Q,?_,?_⟩
  · intro i j hij
    obtain ⟨h₁,h₂⟩ := hball hballt i j hij ht.ne'
    have hlo : 1 ≤ dist (Q i) (Q j)^2 := by
      rw [formula,le_div_iff₀ (sq_pos_of_pos hden),one_mul,hden2]
      exact h₁
    have hhi : dist (Q i) (Q j)^2 < (D:ℝ)^2 := by
      rw [formula,div_lt_iff₀ (sq_pos_of_pos hden),hden2]
      exact h₂
    exact ⟨by nlinarith only [hlo,dist_nonneg (x:=Q i) (y:=Q j)],
      (sq_lt_sq₀ dist_nonneg (by positivity)).mp hhi⟩
  · intro i j hax
    have hs : dist (Q i) (Q j)^2=1 := by
      rw [formula,show f i j t=1+t^2 from unit_sq u hu hax t,hden2,div_self (by positivity)]
    have hn : 0≤dist (Q i) (Q j) := dist_nonneg
    nlinarith only [hs,hn]

#print axioms competitor

end W57.CoordinateBend

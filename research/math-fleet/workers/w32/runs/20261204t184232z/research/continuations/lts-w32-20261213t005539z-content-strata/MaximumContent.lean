namespace Fleet661MaximumContent

/-- The weighted-cut quadratic is increasing on the relevant interval. -/
theorem weighted_cut_upper (m S L W : ℝ)
    (hm : 0 ≤ m) (hLW : L ≤ W) (hS : S ≤ m*L/2) :
    m*S*W-S^2 ≤ m^2*(L*W/2-L^2/4) := by
  have h1 : 0 ≤ m*L/2-S := sub_nonneg.mpr hS
  have h2 : 0 ≤ m*W-(m*L/2+S) := by
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hLW)]
  nlinarith [mul_nonneg h1 h2]

/-- Collect the logarithmic secant and weighted-cut bounds. -/
theorem collect_log_budget (m L W c e : ℝ)
    (h : (m-1)*(L-2*c)-2*e ≤ m*L-m*L^2/(2*W)) :
    m*L^2/(2*W) ≤ L+2*(m-1)*c+2*e := by
  nlinarith only [h]

/-- Shared content of two endpoints divides the radial-index difference
after multiplication by the other modulus. -/
theorem common_content_congruence (Q P s s' t t' d a b : ℤ)
    (hP : d ∣ P) (ha : d ∣ a) (hb : d ∣ b)
    (he : Q*s+P*t-2*a=Q*s'+P*t'-2*b) : d ∣ Q*(s-s') := by
  obtain ⟨u, hu⟩ := hP
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  refine ⟨u*(t'-t)+2*(v-w), ?_⟩
  rw [hu,hv,hw] at he
  linear_combination he

/-- The numerical constant in the uniform four-fiber obstruction. -/
theorem five_exclusion (l : ℝ) (hl : (31:ℝ)/64 ≤ l)
    (h : l^2/2-l/5 ≤ (1:ℝ)/128) : False := by
  nlinarith [sq_nonneg (l-(31:ℝ)/64)]

end Fleet661MaximumContent

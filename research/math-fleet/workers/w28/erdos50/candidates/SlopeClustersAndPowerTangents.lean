import Mathlib

namespace MathFleet.W28.SlopeClusters

/-- The oriented quotient uses the same sign convention on either side. -/
private def quotient (F : ℝ → ℝ) (x e h : ℝ) : ℝ :=
  (F (x + e*h) - F x) / (e*h)

private theorem hit_every_slope {q : ℝ → ℝ} (hc : ContinuousOn q (Set.Ioi 0))
    (low : ∀ s > (0:ℝ), ∀ δ > (0:ℝ), ∃ a, 0<a ∧ a<δ ∧ q a<s)
    (high : ∀ s > (0:ℝ), ∀ δ > (0:ℝ), ∃ b, 0<b ∧ b<δ ∧ s<q b)
    (s δ : ℝ) (hs : 0<s) (hδ : 0<δ) : ∃ h, 0<h ∧ h<δ ∧ q h=s := by
  obtain ⟨b,hb,hbδ,hsb⟩ := high s hs δ hδ
  obtain ⟨a,ha,hab,has⟩ := low s hs b hb
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun z hz => lt_of_lt_of_le ha hz.1
  obtain ⟨h,hh,he⟩ := intermediate_value_Icc hab.le (hc.mono hsub)
    (show s ∈ Set.Icc (q a) (q b) from ⟨has.le,hsb.le⟩)
  exact ⟨h,lt_of_lt_of_le ha hh.1,lt_of_le_of_lt hh.2 hbδ,he⟩

private theorem power_tangent (F : ℝ → ℝ) (x d t : ℝ) (hx : 0<x) (hx1 : x<1)
    (hf : HasDerivWithinAt F d (Set.Icc 0 1) x) :
    HasDerivAt (fun y : ℝ => F (x*(y/x)^t)) (d*t) x := by
  have he : x ≠ 0 := ne_of_gt hx
  have hlin : HasDerivAt (fun y : ℝ => y/x) (1/x) x :=
    (hasDerivAt_id x).div_const x
  have hr : HasDerivAt (fun z : ℝ => z^t) t (x/x) := by
    simpa [he] using (Real.hasDerivAt_rpow_const (x:=1) (p:=t) (Or.inl (by norm_num)))
  have inner : HasDerivAt (fun y : ℝ => x*(y/x)^t) (x*(t*(1/x))) x :=
    HasDerivAt.const_mul x (hr.comp x hlin)
  have slope : x*(t*(1/x)) = t := by field_simp [he] <;> ring
  rw [slope] at inner
  have hf' : HasDerivAt F d (x*(x/x)^t) := by
    simpa [he] using hf.hasDerivAt (Icc_mem_nhds hx hx1)
  exact hf'.comp x inner

/-- The continuous one-sided quotient attains any intermediate slope at
arbitrarily short distances. An interior derivative of the registered CDF
transports under a power change of variable fixing its centre. -/
theorem oriented_slopes_and_power_tangents :
    (∀ (F : ℝ → ℝ) (x e : ℝ), Continuous F → e≠0 →
      (∀ s > (0:ℝ), ∀ δ > (0:ℝ), ∃ a, 0<a ∧ a<δ ∧ quotient F x e a<s) →
      (∀ s > (0:ℝ), ∀ δ > (0:ℝ), ∃ b, 0<b ∧ b<δ ∧ s<quotient F x e b) →
      ∀ s > (0:ℝ), ∀ δ > (0:ℝ), ∃ h, 0<h ∧ h<δ ∧ quotient F x e h=s) ∧
    (∀ (F : ℝ → ℝ) (x d t : ℝ), 0<x → x<1 →
      HasDerivWithinAt F d (Set.Icc 0 1) x →
      HasDerivAt (fun y : ℝ => F (x*(y/x)^t)) (d*t) x) := by
  refine ⟨?_,power_tangent⟩
  intro F x e hf he hlow hhigh s hs δ hδ
  have hc : ContinuousOn (quotient F x e) (Set.Ioi 0) := by
    unfold quotient
    apply ContinuousOn.div
    · exact ((hf.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
    · intro z hz
      exact mul_ne_zero he (ne_of_gt hz)
  exact hit_every_slope hc hlow hhigh s δ hs hδ

end MathFleet.W28.SlopeClusters

import Mathlib

open Filter
open scoped Topology

namespace W57.DirectionRotation

/-- Stereographic rotation parameter, centered at the identity. -/
noncomputable def turn (x : ℂ) (t : ℝ) : ℂ :=
  ⟨((1-t^2)*x.re-2*t*x.im)/(1+t^2),((1-t^2)*x.im+2*t*x.re)/(1+t^2)⟩

theorem turn_zero (x : ℂ) : turn x 0=x := by
  obtain ⟨a,b⟩ := x
  simp [turn]

theorem turn_normSq (x : ℂ) (t : ℝ) : Complex.normSq (turn x t)=Complex.normSq x := by
  have hn : (1+t^2)≠0 := by positivity
  simp only [turn,Complex.normSq_apply]
  field_simp
  <;> ring

private noncomputable def cross (x z : ℂ) := x.re*z.im-x.im*z.re
private noncomputable def slope (x z : ℂ) := x.re^2+x.im^2-z.re*x.re-z.im*x.im

private theorem difference (z x : ℂ) (t : ℝ) :
    Complex.normSq (z-x+turn x t)-Complex.normSq z =
      4*t*(cross x z+t*slope x z)/(1+t^2) := by
  have hn : (1+t^2)≠0 := by positivity
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,turn,cross,slope]
  field_simp
  <;> ring

/-- A local length minimum under independent rotation of one summand forces that
summand to be parallel to the complete displacement. -/
theorem parallel_at_min (z x : ℂ)
    (h : ∀ᶠ t : ℝ in 𝓝 0, Complex.normSq z ≤ Complex.normSq (z-x+turn x t)) :
    x.re*z.im-x.im*z.re=0 := by
  change cross x z=0
  let G (t : ℝ) := cross x z+t*slope x z
  have cont : Continuous G := by dsimp [G]; fun_prop
  have hp : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t*G t := by
    filter_upwards [h] with t he
    have hs := sub_nonneg.mpr he
    rw [difference] at hs
    have hpos : 0<(1+t^2) := by positivity
    have hh := (le_div_iff₀ hpos).mp hs
    simp only [zero_mul] at hh
    change 0≤t*(cross x z+t*slope x z)
    nlinarith only [hh]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg|hpos
  · have h₀ : G 0 < 0 := by simpa only [G,zero_mul,add_zero] using hneg
    have he := hp.and (cont.continuousAt.eventually (gt_mem_nhds h₀))
    obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
    have ht : 0<r/2 := by positivity
    have hd : dist (r/2) (0:ℝ)<r := by rw [Real.dist_eq,sub_zero,abs_of_pos ht]; linarith
    have hh := hs hd
    exact (mul_neg_of_pos_of_neg ht hh.2).not_ge hh.1
  · have h₀ : 0 < G 0 := by simpa only [G,zero_mul,add_zero] using hpos
    have he := hp.and (cont.continuousAt.eventually (lt_mem_nhds h₀))
    obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
    have ht : 0<r/2 := by positivity
    have hd : dist (-(r/2)) (0:ℝ)<r := by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos ht]; linarith
    have hh := hs hd
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hh.2).not_ge hh.1

#print axioms parallel_at_min

end W57.DirectionRotation

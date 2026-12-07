import Mathlib

open Set Metric
open scoped Classical

namespace W57.VerticalSlice

/-- Every vertical fiber of a compact convex body through an interior point of
the horizontal axis is a closed interval with endpoints strictly on opposite sides. -/
theorem slice_extrema {K : Set ℂ} (hk : IsCompact K) (hcv : Convex ℝ K)
    {x : ℝ} (hc : (⟨x,0⟩ : ℂ) ∈ interior K) :
    ∃ l u : ℝ, l < 0 ∧ 0 < u ∧
      (∀ y : ℝ, (⟨x,y⟩ : ℂ) ∈ K ↔ l ≤ y ∧ y ≤ u) ∧
      (⟨x,l⟩ : ℂ) ∉ interior K ∧ (⟨x,u⟩ : ℂ) ∉ interior K := by
  let f (y : ℝ) : ℂ := ⟨x,y⟩
  have hf : Continuous f := by
    have heq : f = fun y : ℝ => (x:ℂ) + (y:ℂ)*Complex.I := by
      funext y
      apply Complex.ext <;> simp [f]
    rw [heq]
    fun_prop
  have bump (y : ℝ) (hy : f y ∈ interior K) :
      ∃ a b : ℝ, a < y ∧ y < b ∧ f a ∈ K ∧ f b ∈ K := by
    have hopen : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
    obtain ⟨r,hr,hrb⟩ := Metric.isOpen_iff.mp hopen y hy
    refine ⟨y-r/2,y+r/2,by linarith,by linarith,?_,?_⟩
    · apply interior_subset
      apply hrb
      rw [Metric.mem_ball,Real.dist_eq,show y-r/2-y = -(r/2) by ring,abs_neg,abs_of_pos (by positivity)]
      linarith
    · apply interior_subset
      apply hrb
      rw [Metric.mem_ball,Real.dist_eq,show y+r/2-y = r/2 by ring,abs_of_pos (by positivity)]
      linarith
  let sl := K ∩ {z : ℂ | z.re = x}
  have hks : IsCompact sl := hk.inter_right (isClosed_eq Complex.continuous_re continuous_const)
  have hne : sl.Nonempty := ⟨f 0,interior_subset hc,rfl⟩
  obtain ⟨p,hp,hmin⟩ := hks.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨q,hq,hmax⟩ := hks.exists_isMaxOn hne Complex.continuous_im.continuousOn
  have fp : f p.im = p := Complex.ext hp.2.symm rfl
  have fq : f q.im = q := Complex.ext hq.2.symm rfl
  have bound (y : ℝ) (hy : f y ∈ K) : p.im ≤ y ∧ y ≤ q.im := by
    have hm : f y ∈ sl := ⟨hy,rfl⟩
    exact ⟨hmin hm,hmax hm⟩
  obtain ⟨a,b,ha,hb,haK,hbK⟩ := bump 0 hc
  have hlow := (bound a haK).1.trans_lt ha
  have hupp := hb.trans_le (bound b hbK).2
  refine ⟨p.im,q.im,hlow,hupp,?_,?_,?_⟩
  · intro y
    refine ⟨bound y,?_⟩
    rintro ⟨hy₁,hy₂⟩
    have hpos : 0 < q.im-p.im := by linarith
    let t := (y-p.im)/(q.im-p.im)
    have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
    have ht' : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hconv := hcv hp.1 hq.1 (sub_nonneg.mpr ht') ht (by ring : 1-t+t=1)
    have hmul : t*(q.im-p.im)=y-p.im := div_mul_cancel₀ _ hpos.ne'
    have he : (1-t) • p+t • q = f y := by
      apply Complex.ext
      · simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,show p.re=x from hp.2,show q.re=x from hq.2]
        change (1-t)*x+t*x=x
        ring
      · simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,add_zero]
        change (1-t)*p.im+t*q.im=y
        linarith only [hmul]
    change f y ∈ K
    rw [← he]
    exact hconv
  · intro h
    obtain ⟨a,_,ha,_,haK,_⟩ := bump p.im h
    exact (bound a haK).1.not_gt ha
  · intro h
    obtain ⟨_,b,_,hb,_,hbK⟩ := bump q.im h
    exact (bound b hbK).2.not_gt hb

/-- Strict convexity puts each interior point of a horizontal diameter chord in the interior. -/
theorem axis_interior {K : Set ℂ} (hK : StrictConvex ℝ K) {l x r : ℝ}
    (hl : (l : ℂ) ∈ K) (hr : (r : ℂ) ∈ K) (hx : l < x) (hx' : x < r) :
    (⟨x,0⟩ : ℂ) ∈ interior K := by
  let t := (x-l)/(r-l)
  have hpos : 0 < r-l := by linarith
  have ht : 0 < t := div_pos (by linarith) hpos
  have ht' : t < 1 := (div_lt_one hpos).mpr (by linarith)
  have hn : (l : ℂ) ≠ (r : ℂ) := by exact_mod_cast (hx.trans hx').ne
  have hi := hK hl hr hn (sub_pos.mpr ht') ht (by ring : 1-t+t=1)
  have hmul : t*(r-l)=x-l := div_mul_cancel₀ _ hpos.ne'
  have he : (1-t) • (l:ℂ) + t • (r:ℂ) = (⟨x,0⟩:ℂ) := by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> try linarith only [hmul]
  exact he ▸ hi

#print axioms slice_extrema
#print axioms axis_interior

end W57.VerticalSlice

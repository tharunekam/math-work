import QueueHoldingBounds

noncomputable section
namespace WastlundQueueHoldingTilt
open WastlundQueueHoldingProducts

def scale (x a : ℝ) : ℝ := (1-x)*a/(1-a*x)
def factor (x : ℝ) : List ℝ → ℝ
  | [] => 1
  | a :: xs => (1-a*x)⁻¹ * factor x xs

/-- No normalization by the total mass has been applied yet. -/
def tilt (x : ℝ) (p : Atom) : Atom :=
  ⟨p.weight*factor x p.scales, p.scales.map (scale x)⟩

theorem denominator_pos {a x : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hx : x < 1) : 0 < 1-a*x := by
  by_cases h : 0 ≤ x
  · have q := mul_le_mul_of_nonneg_right ha₁ h
    linarith
  · have q := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h)
    linarith

theorem scale_bounds {x a : ℝ} (hx : x < 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    0 ≤ scale x a ∧ scale x a ≤ 1 := by
  have h := denominator_pos ha ha₁ hx
  refine ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) ha) h.le, ?_⟩
  unfold scale
  apply (div_le_one h).mpr
  nlinarith

theorem factor_positive (x : ℝ) (hx : x < 1) (ys : List ℝ)
    (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ 1) : 0 < factor x ys := by
  induction ys with
  | nil => simp [factor]
  | cons a xs ih =>
    have hg := hy a (by simp)
    exact mul_pos (inv_pos.mpr (denominator_pos hg.1 hg.2 hx))
      (ih (fun b hb => hy b (List.mem_cons_of_mem _ hb)))

theorem admissible_tilt {x : ℝ} (hx : x < 1) (p : Atom) (hp : admissible p) :
    admissible (tilt x p) ∧ (tilt x p).scales.length = p.scales.length := by
  refine ⟨⟨mul_nonneg hp.1 (factor_positive x hx p.scales hp.2).le,?_⟩, by simp [tilt]⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact scale_bounds hx (hp.2 b hb).1 (hp.2 b hb).2

theorem holding_shift {x a : ℝ} (hx : x < 1) (ha : 0 ≤ a) (ha₁ : a ≤ 1) (v : ℂ) :
    holding a ((x:ℂ)+(1-(x:ℂ))*v) =
      (((1-a*x)⁻¹ : ℝ):ℂ) * holding (scale x a) v := by
  have h' : (1-(a:ℂ)*(x:ℂ)) ≠ 0 := by exact_mod_cast (denominator_pos ha ha₁ hx).ne'
  have he : 1-(a:ℂ)*((x:ℂ)+(1-(x:ℂ))*v) =
      ((1-a*x:ℝ):ℂ)*(1-(scale x a:ℂ)*v) := by
    unfold scale
    push_cast
    field_simp [h'] <;> ring
  unfold holding
  rw [he, mul_inv_rev, Complex.ofReal_inv]
  exact mul_comm _ _

theorem product_shift (x : ℝ) (hx : x < 1) (v : ℂ) (ss : List ℝ)
    (hg : ∀ a ∈ ss, 0 ≤ a ∧ a ≤ 1) :
    product ((x:ℂ)+(1-(x:ℂ))*v) ss =
      (factor x ss:ℂ) * product v (ss.map (scale x)) := by
  induction ss with
  | nil => simp [product,factor]
  | cons a xs ih =>
    have ha := hg a (by simp)
    have hs := ih (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    simp only [product,factor,List.map_cons,Complex.ofReal_mul]
    rw [holding_shift hx ha.1 ha.2,hs]
    ring

/-- A real change of origin preserves a positive holding mixture exactly,
including any evaluation at which Lean uses its totalized reciprocal. -/
theorem eval_shift (x : ℝ) (hx : x < 1) (v : ℂ) (ps : List Atom)
    (hs : ∀ p ∈ ps, admissible p) :
    eval ((x:ℂ)+(1-(x:ℂ))*v) ps = eval v (ps.map (tilt x)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := hs p (by simp)
    have ht := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    simp only [eval,List.map_cons,tilt,Complex.ofReal_mul]
    rw [product_shift x hx v p.scales hp.2,ht]
    ring

theorem tilted_mass (x : ℝ) (hx : x < 1) (ps : List Atom)
    (hs : ∀ p ∈ ps, admissible p) : eval (x:ℂ) ps =
      (((ps.map (tilt x)).map Atom.weight).sum:ℝ) := by
  have h := eval_shift x hx 0 ps hs
  simpa only [mul_zero,add_zero,eval_zero] using h

end WastlundQueueHoldingTilt

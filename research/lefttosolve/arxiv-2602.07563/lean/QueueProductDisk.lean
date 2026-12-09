import QueueHoldingProducts

noncomputable section
namespace WastlundQueueProductDisk
open WastlundQueueHoldingProducts

private theorem oneStep {a : ℝ} {u : ℂ} (ha : 0 ≤ a) (hb : a ≤ 1) (hu : ‖u‖ < 1) :
    ‖holding a u‖ ≤ 1/(1-‖u‖) ∧ ‖holding a u-1‖ ≤ ‖u‖/(1-‖u‖) := by
  have hprod : ‖(a:ℂ)*u‖ ≤ ‖u‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) hb
  have ht := norm_sub_norm_le (1:ℂ) ((a:ℂ)*u)
  rw [norm_one] at ht
  have hp : 1-‖u‖ ≤ ‖1-(a:ℂ)*u‖ := by linarith
  have hp0 : 0 < 1-‖u‖ := sub_pos.mpr hu
  have hn : 1-(a:ℂ)*u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hp0 hp)
  have hi : ‖holding a u‖ ≤ 1/(1-‖u‖) := by
    unfold holding
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hp0 hp
  refine ⟨hi, ?_⟩
  have h : holding a u-1 = (a:ℂ)*u*holding a u := by
    unfold holding
    field_simp [hn] <;> ring
  rw [h,norm_mul]
  calc
    _ ≤ ‖u‖*(1/(1-‖u‖)) := mul_le_mul hprod hi (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

theorem deviation (xs : List ℝ) (u : ℂ) (hs : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1)
    (hr : (xs.length:ℝ)*‖u‖ ≤ 1/2) :
    ‖product u xs-1‖ ≤ 2*(xs.length:ℝ)*‖u‖ := by
  induction xs with
  | nil => simp [product]
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := hs a (by simp)
    have hxs : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1 := by
      intro b h
      exact hs b (by simp [h])
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hr ⊢
    have hu0 := norm_nonneg u
    have hn : 0 ≤ (xs.length:ℝ) := by positivity
    have hn' := mul_nonneg hn hu0
    have hu : ‖u‖ < 1 := by nlinarith only [hr,hn',hu0]
    have hr' : (xs.length:ℝ)*‖u‖ ≤ 1/2 := by nlinarith only [hr,hu0]
    have b := ih hxs hr'
    obtain ⟨h₁,h₂⟩ := oneStep ha hb hu
    have hzero : 0 < 1-‖u‖ := sub_pos.mpr hu
    have h : product u (a::xs)-1 = holding a u*(product u xs-1)+(holding a u-1) := by
      simp only [product]; ring
    rw [h]
    calc
      _ ≤ ‖holding a u*(product u xs-1)‖+‖holding a u-1‖ := norm_add_le _ _
      _ ≤ (1/(1-‖u‖))*(2*(xs.length:ℝ)*‖u‖)+ ‖u‖/(1-‖u‖) := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul h₁ b (norm_nonneg _) (le_of_lt (one_div_pos.mpr hzero))) h₂
      _ = (2*(xs.length:ℝ)*‖u‖+‖u‖)/(1-‖u‖) := by ring
      _ ≤ _ := by
        apply (div_le_iff₀ hzero).mpr
        nlinarith only [mul_nonneg hu0 (show 0 ≤ 1-2*((xs.length:ℝ)+1)*‖u‖ by linarith)]

theorem mixDeviation (u : ℂ) (ps : List Atom) (bound : ℝ)
    (hw : ∀ p ∈ ps, 0 ≤ p.weight ∧ ‖product u p.scales-1‖ ≤ bound) :
    ‖eval u ps-(((ps.map Atom.weight).sum : ℝ):ℂ)‖ ≤
      (ps.map Atom.weight).sum * bound := by
  induction ps with
  | nil => simp [eval]
  | cons p ps ih =>
    have h := hw p (by simp)
    have hrest := ih (by intro q hq; exact hw q (by simp [hq]))
    simp only [eval,List.map_cons,List.sum_cons,Complex.ofReal_add]
    have e : (p.weight:ℂ)*product u p.scales+eval u ps-
        ((p.weight:ℂ)+((ps.map Atom.weight).sum:ℝ)) =
      (p.weight:ℂ)*(product u p.scales-1)+(eval u ps-((ps.map Atom.weight).sum:ℝ)) := by ring
    rw [e]
    calc
      _ ≤ ‖(p.weight:ℂ)*(product u p.scales-1)‖+‖eval u ps-((ps.map Atom.weight).sum:ℝ)‖ := norm_add_le _ _
      _ ≤ p.weight*bound+(ps.map Atom.weight).sum*bound := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
        exact add_le_add (mul_le_mul_of_nonneg_left h.2 h.1) hrest
      _ = _ := by ring

end WastlundQueueProductDisk

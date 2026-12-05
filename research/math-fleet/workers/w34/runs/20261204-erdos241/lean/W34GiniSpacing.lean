import W34SmoothFibers

/-! # Local smoothing and the explicit scalar constants in the Gini spacing argument -/

open scoped BigOperators

namespace W34GiniSpacing

open W34GroupSigned W34SmoothFibers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem localized_signed_cap {A S : Finset G} (hb : IsB3 A)
    (hAS : A ⊆ S) {w : G → ℝ} (hw : ∀ t ∈ S, 0 ≤ w t)
    (hn : ∑ t ∈ S, w t ≤ 1) :
    (∑ t ∈ S, ((tripleFiber A t).card : ℝ) * w t) ≤
      2 + (2*(A.card:ℝ)-2) * ∑ a ∈ A, w a := by
  classical
  let c : ℝ := 2*(A.card:ℝ)-2
  have hsplit :
      (∑ t ∈ S, (if t ∈ A then c else 0)*w t) = c * ∑ a ∈ A, w a := by
    calc
      _ = ∑ t ∈ S, if t ∈ A then c*w t else 0 := by
        apply Finset.sum_congr rfl
        intro t ht
        by_cases h : t ∈ A <;> simp [h]
      _ = ∑ t ∈ S.filter (fun t => t ∈ A), c*w t := (Finset.sum_filter _ _).symm
      _ = c * ∑ a ∈ A, w a := by
        have he : S.filter (fun t => t ∈ A) = A := by
          ext t
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hAS h,h⟩⟩
        rw [he,Finset.mul_sum]
  have hcap (t : G) (ht : t ∈ S) :
      ((tripleFiber A t).card:ℝ)*w t ≤ (2+(if t ∈ A then c else 0))*w t :=
    mul_le_mul_of_nonneg_right (real_fiber_cap hb t) (hw t ht)
  have h := Finset.sum_le_sum hcap
  simp only [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hsplit] at h
  dsimp [c] at h
  linarith only [h,hn]

omit [AddCommGroup G] [DecidableEq G] in
theorem localized_peak {A B : Finset G} {w : G → ℝ} {K : ℝ} (hBA : B ⊆ A)
    (hzero : ∀ a ∈ A, a ∉ B → w a = 0) (hmax : ∀ b ∈ B, w b ≤ K) :
    (∑ a ∈ A, w a) ≤ (B.card:ℝ)*K := by
  calc
    _ = ∑ b ∈ B, w b := (Finset.sum_subset hBA hzero).symm
    _ ≤ ∑ _b ∈ B, K := Finset.sum_le_sum hmax
    _ = _ := by simp

theorem smoothed_triple_bound {A B S : Finset G} (hb : IsB3 A) (ha : A.Nonempty)
    (hAS : A ⊆ S) (hBA : B ⊆ A) {w : G → ℝ} {H : ℝ} (hH : 0 < H)
    (hw : ∀ t ∈ S, 0 ≤ w t) (hn : ∑ t ∈ S, w t ≤ 1)
    (hz : ∀ a ∈ A, a ∉ B → w a = 0) (hk : ∀ b ∈ B, w b ≤ 3/(4*H)) :
    (∑ t ∈ S, ((tripleFiber A t).card:ℝ)*w t) ≤
      2 + 3*((A.card:ℝ)-1)*(B.card:ℝ)/(2*H) := by
  have hm : (1:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast (show 1 ≤ A.card from Finset.card_pos.mpr ha)
  have hc : 0 ≤ 2*(A.card:ℝ)-2 := by linarith
  have h := localized_signed_cap hb hAS hw hn
  have h' := mul_le_mul_of_nonneg_left (localized_peak hBA hz hk) hc
  calc
    _ ≤ 2 + (2*(A.card:ℝ)-2) * ((B.card:ℝ)*(3/(4*H))) := by linarith only [h,h']
    _ = _ := by field_simp [ne_of_gt hH]; ring

theorem scalar_gap {δ : ℝ} (hn : 0 ≤ δ) (h : (1:ℝ)/810 ≤ δ + Real.sqrt (45*δ)) :
    (1:ℝ)/36450000 < δ := by
  by_contra! hu
  have he := Real.sq_sqrt (show 0 ≤ 45*δ by positivity)
  have hs : Real.sqrt (45*δ) ≤ 1/900 := by
    by_contra! hp
    nlinarith only [he,hu,mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 1/900) hp]
  linarith only [h,hs,hu]

theorem spacing_ratio {C : ℝ} (h : (1:ℝ)/36450000 < C-2/9) :
    (2/9:ℝ)*(1+1/8100000) < C := by linarith only [h]

theorem undo_jitter {G₀ H m b : ℝ} (hm : 0 < m) (hH : 0 < H) (hb : 0 ≤ b)
    (h : (2/9:ℝ)*(1+1/8100000) <
      (G₀+H/3) * ((2+3*b/(2*H))/m^3)) :
    ((1+1/8100000)*m^3/9)/(1+3*b/(4*H))-H/3 < G₀ := by
  have hd : 0 < 1+3*b/(4*H) := by positivity
  have hn : 0 < m^3 := pow_pos hm _
  have hbnd : ((2/9:ℝ)*(1+1/8100000))*m^3 <
      (G₀+H/3)*(2+3*b/(2*H)) := by
    apply (lt_div_iff₀ hn).mp
    simpa only [mul_div_assoc] using h
  apply (sub_lt_iff_lt_add).mpr
  apply (div_lt_iff₀ hd).mpr
  have hfac : 2+3*b/(2*H) = 2*(1+3*b/(4*H)) := by
    field_simp [ne_of_gt hH]
    ring
  rw [hfac] at hbnd
  nlinarith only [hbnd]

end W34GiniSpacing

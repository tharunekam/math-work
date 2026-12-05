import Mathlib

/-! A cross-ratio obstruction for solutions of a field endomorphism equation. -/

namespace W65.GoldIntersection

variable {F : Type*} [Field F]

private def cross (a b c d : F) : F := (a-c)*(b-d) / ((a-d)*(b-c))

private theorem mapped_cross (σ : F →+* F) (a b c d : F) :
    σ (cross a b c d) = cross (σ a) (σ b) (σ c) (σ d) := by
  simp only [cross, map_div₀, map_mul, map_sub]

private theorem inverse_cross (a b c d k t : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hk : k ≠ 0) (had : a ≠ d) (hbc : b ≠ c) :
    cross (t+k/a) (t+k/b) (t+k/c) (t+k/d) = cross a b c d := by
  have diff (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
      (t+k/x) - (t+k/y) = (-k) * (x-y) / (x*y) := by
    field_simp
    ring
  rw [cross, cross, diff _ _ ha hc, diff _ _ hb hd, diff _ _ ha hd, diff _ _ hb hc]
  have ad := sub_ne_zero.mpr had
  have bc := sub_ne_zero.mpr hbc
  field_simp
  <;> ring

/-- If the only scalars fixed by σ are zero and one, four distinct nonzero
solutions of σ(x) = t + k/x cannot exist for k nonzero. -/
theorem no_four (σ : F →+* F)
    (fixed : ∀ x : F, σ x = x → x = 0 ∨ x = 1)
    {t k a b c d : F} (hk : k ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ea : σ a = t + k/a) (eb : σ b = t + k/b)
    (ec : σ c = t + k/c) (ed : σ d = t + k/d) : False := by
  have invariant : σ (cross a b c d) = cross a b c d := by
    rw [mapped_cross, ea, eb, ec, ed]
    exact inverse_cross a b c d k t ha hb hc hd hk had hbc
  have denom : (a-d)*(b-c) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr had) (sub_ne_zero.mpr hbc)
  rcases fixed _ invariant with h | h
  · exact (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac) (sub_ne_zero.mpr hbd)) denom) h
  · change (a-c)*(b-d) / ((a-d)*(b-c)) = 1 at h
    have eql := (div_eq_iff denom).mp h
    have vanishes : (a-b)*(c-d) = 0 := by linear_combination eql
    exact (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hcd)) vanishes

/-- An immediate application to the fibers of x^5+x when fourth powering is
the given field endomorphism and its fixed field has only two elements. -/
theorem quintic_no_four (σ : F →+* F) (sigma_pow : ∀ x : F, σ x = x^4)
    (fixed : ∀ x : F, σ x = x → x = 0 ∨ x = 1)
    {k a b c d : F} (hk : k ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ea : a^5+a = k) (eb : b^5+b = k) (ec : c^5+c = k) (ed : d^5+d = k) :
    False := by
  have root {x : F} (h : x^5+x = k) : x ≠ 0 ∧ σ x = -1+k/x := by
    have hx : x ≠ 0 := by
      rintro rfl
      simp only [zero_pow (by decide : 5 ≠ 0), zero_add] at h
      exact hk h.symm
    refine ⟨hx, ?_⟩
    rw [sigma_pow]
    field_simp
    linear_combination h
  obtain ⟨ha, sa⟩ := root ea
  obtain ⟨hb, sb⟩ := root eb
  obtain ⟨hc, sc⟩ := root ec
  obtain ⟨hd, sd⟩ := root ed
  exact no_four σ fixed hk ha hb hc hd hab hac had hbc hbd hcd sa sb sc sd

#print axioms no_four
#print axioms quintic_no_four

end W65.GoldIntersection

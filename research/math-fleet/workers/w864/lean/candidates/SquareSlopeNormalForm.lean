import OMAStatements.S_mse_3336724

namespace MathFleet.W864

/-- Necessary and sufficient integer equations for a factor pair of square shifted ratio. -/
theorem square_slope_normal_form (a b g k : ℤ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    (1 + g*a^2) * (1 + g*b^2) = k^4 + 1 ↔
    ∃ t h : ℤ, 0 < t ∧ 0 < h ∧ g*h = t^2 ∧
      a^2 + b^2 = 2*a*b*t+h ∧ k^2 = g*a*b+t := by
  constructor
  · intro he
    have hgS := mul_pos hg (add_pos (pow_pos ha 2) (pow_pos hb 2))
    have hk : g*a*b < k^2 := by
      by_contra! h
      have hsq := mul_self_le_mul_self (sq_nonneg k) h
      nlinarith [he, hgS, hsq]
    let t := k^2 - g*a*b
    have ht : 0 < t := by dsimp [t]; omega
    let h := a^2 + b^2 - 2*a*b*t
    have hgh : g*h = t^2 := by dsimp [h,t]; nlinarith [he]
    have hh : 0 < h := by
      by_contra! hn
      have hnp := mul_nonpos_of_nonneg_of_nonpos hg.le hn
      nlinarith [pow_pos ht 2]
    exact ⟨t,h,ht,hh,hgh,by dsimp [h]; ring,by dsimp [t]; ring⟩
  · rintro ⟨t,h,_ht,_hh,hgh,hab,hk⟩
    have hsum := congrArg (fun z : ℤ => g*z) hab
    have hsq := congrArg (fun z : ℤ => z^2) hk
    dsimp only at hsum hsq
    nlinarith [hsum,hsq,hgh]

end MathFleet.W864

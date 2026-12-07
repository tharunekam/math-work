import W9061584.OrderedTail
import W9061584.CRTSound

namespace W9061584.Search

/-- Every singleton prime-power factor contributes an even divisor sum. Every
other factor contributes at least two copies of its prime to the product. -/
theorem TailFactors.singleton_budget {lo m r z : ℕ} (h : TailFactors lo m r z) :
    ∃ t ≤ m, 2^t ∣ z ∧ lo^(2*m-t) ≤ r := by
  induction h with
  | nil lo => exact ⟨0, by decide, by simp, by simp⟩
  | @cons lo p e m r z hp ho hl he tail ih =>
    obtain ⟨t, htm, htdiv, hsize⟩ := ih
    have low : lo^(2*m-t) ≤ r :=
      (Nat.pow_le_pow_left (show lo ≤ p+1 by omega) _).trans hsize
    by_cases hs : e=1
    · subst e
      have evenG : 2 ∣ geomSum p 1 := by
        obtain ⟨u,hu⟩ := ho
        refine ⟨u+1, ?_⟩
        simp [geomSum,geomTail]
        omega
      refine ⟨t+1, by omega, ?_, ?_⟩
      · rw [pow_succ']
        exact Nat.mul_dvd_mul evenG htdiv
      · rw [show 2*(m+1)-(t+1) = (2*m-t)+1 by omega, pow_succ', pow_one]
        exact Nat.mul_le_mul hl low
    · have he2 : 2 ≤ e := by omega
      refine ⟨t, by omega, dvd_mul_of_dvd_right htdiv _, ?_⟩
      rw [show 2*(m+1)-t = 2+(2*m-t) by omega, pow_add]
      exact Nat.mul_le_mul ((Nat.pow_le_pow_left hl 2).trans
        (Nat.pow_le_pow_right hp.pos he2)) low

theorem TailFactors.two_dvd_of_size {lo m r z top j : ℕ} (h : TailFactors lo m r z)
    (hlo : 0 < lo) (hj : j ≤ m) (hr : r ≤ top) (hcut : top < lo^(2*m-j+1)) :
    2^j ∣ z := by
  obtain ⟨t, htm, hdiv, hsize⟩ := h.singleton_budget
  have hjt : j ≤ t := by
    by_contra! htj
    have hp := Nat.pow_le_pow_right hlo (show 2*m-j+1 ≤ 2*m-t by omega)
    exact (not_lt_of_ge (hp.trans (hsize.trans hr))) hcut
  exact (pow_dvd_pow 2 hjt).trans hdiv

/-- The largest mandatory exponent of two witnessed by the coarse size bound. -/
def twoIndex (lo m top : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if top < lo^(2*m-(j+1)+1) then j+1 else twoIndex lo m top j

def twoStretch (lo m top : ℕ) : ℕ :=
  if lo ≤ 1 then 1 else 2^(twoIndex lo m top m)

theorem TailFactors.twoStretch_dvd {lo m r z top : ℕ} (h : TailFactors lo m r z)
    (hr : r ≤ top) : twoStretch lo m top ∣ z := by
  by_cases small : lo ≤ 1
  · simp [twoStretch,small]
  have every : ∀ j ≤ m, 2^(twoIndex lo m top j) ∣ z := by
    intro j
    induction j with
    | zero => simp [twoIndex]
    | succ j ih =>
      intro hj
      rw [twoIndex]
      split
      next hc => exact h.two_dvd_of_size (by omega) hj hr hc
      next => exact ih (by omega)
  simpa [twoStretch,small] using every m (Nat.le_refl _)

/-- The quotient and reduced congruence may use different sigma factors if a
certified divisor of the remaining sigma is available. -/
theorem crtCheck_hit_with_denominator {a s den δ g m lo top R T : ℕ}
    (ds : List ℕ) (hd : δ ∈ ds) (hden : 0 < den) (hg : g = Nat.gcd den (2*a))
    (hdiv : g ∣ δ) (hr : 0 < R) (htop : R ≤ top) (hEq : den*T = (2*a)*R+δ)
    (hT : tailReject m R ((2*a*R+δ)/s) lo = false) :
    crtCheck a s g m lo top (den/g) ds = false := by
  cases hx : crtCheck a s g m lo top (den/g) ds with
  | false => rfl
  | true =>
    unfold crtCheck at hx
    have hmem := List.all_eq_true.mp hx δ hd
    rw [← cofactor_mod hden hg hdiv hEq] at hmem
    obtain ⟨k,hk⟩ := congruence_start R (den/g) hr
    have hf := residueScan_hit htop hT 18 _ k hk
    exact False.elim (by simp [hf] at hmem)

end W9061584.Search

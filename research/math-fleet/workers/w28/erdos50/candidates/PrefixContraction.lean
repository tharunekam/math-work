import Mathlib

namespace MathFleet.W28.PrefixContraction

/-- A density recurrence at scale h only uses density values at scales at least 2h.
    B supplies the bound above the starting radius. The theorem retains the
    explicit constant max B (C / (1 - k)). -/
theorem dyadic_density_bootstrap (D : ℝ → ℝ) (r B C k : ℝ)
    (hr : 0 < r) (hk : 0 ≤ k) (hk' : k < 1)
    (hlarge : ∀ t : ℝ, r ≤ t → D t ≤ B)
    (hstep : ∀ h : ℝ, 0 < h → h < r →
      D h ≤ C + k * sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t}) :
    ∀ h : ℝ, 0 < h → D h ≤ max B (C / (1-k)) := by
  let K := max B (C / (1-k))
  have hBK : B ≤ K := le_max_left _ _
  have hCK : C / (1-k) ≤ K := le_max_right _ _
  have hfix : C + k*K ≤ K := by
    have h := (div_le_iff₀ (sub_pos.mpr hk')).1 hCK
    nlinarith only [h]
  have hband : ∀ (n : ℕ) (h : ℝ), 0 < h → r ≤ (2:ℝ)^n * h → D h ≤ K := by
    intro n
    induction n with
    | zero =>
      intro h _ hh
      exact (hlarge h (by simpa using hh)).trans hBK
    | succ n ih =>
      intro h hh hscale
      by_cases hb : r ≤ h
      · exact (hlarge h hb).trans hBK
      · have hne : ({v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t} : Set ℝ).Nonempty :=
          ⟨D (2*h), 2*h, le_rfl, rfl⟩
        have hsup : sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t} ≤ K := by
          apply csSup_le hne
          intro v hv
          obtain ⟨t,ht,rfl⟩ := hv
          apply ih t (by linarith)
          calc
            r ≤ (2:ℝ)^(n+1)*h := hscale
            _ = (2:ℝ)^n*(2*h) := by rw [pow_succ]; ring
            _ ≤ (2:ℝ)^n*t := mul_le_mul_of_nonneg_left ht (by positivity)
        calc
          D h ≤ C+k*sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t} :=
            hstep h hh (lt_of_not_ge hb)
          _ ≤ C+k*K := add_le_add_left (mul_le_mul_of_nonneg_left hsup hk) C
          _ ≤ K := hfix
  have hpowers (n : ℕ) : (n:ℝ)+1 ≤ (2:ℝ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith
  intro h hh
  obtain ⟨n,hn⟩ := exists_nat_gt (r / h)
  apply hband n h hh
  apply (div_le_iff₀ hh).1
  have hp := hpowers n
  linarith

/-- The Bonferroni bound may be available only up to arbitrarily small positive
    errors. The left-half density error then vanishes, and the same bound forces
    the error in any other fixed window to vanish. -/
theorem avoidance_error_zero (α H E : ℝ) (hα : (1:ℝ)/2 < α)
    (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hleft : ∀ ε : ℝ, 0 < ε → H ≤ (1/α-1)*H+ε)
    (hwindow : ∀ ε : ℝ, 0 < ε → E ≤ (1/α-1)*H+ε) :
    H = 0 ∧ E = 0 := by
  have remove_error (x y : ℝ) (hyp : ∀ ε : ℝ, 0 < ε → x ≤ y+ε) : x ≤ y := by
    by_contra! h
    have hh := hyp ((x-y)/2) (by linarith)
    linarith
  have hc : 1/α-1 < 1 := by
    have hpos : 0 < α := by linarith
    have hfrac : (1:ℝ)/α < 2 := (div_lt_iff₀ hpos).2 (by linarith)
    linarith
  have hself := remove_error _ _ hleft
  have hzero : H = 0 := by
    by_contra h
    have hp : 0 < H := lt_of_le_of_ne hH (Ne.symm h)
    have hlt := mul_lt_mul_of_pos_right hc hp
    exact (not_lt_of_ge hself) (by simpa only [one_mul] using hlt)
  have he := remove_error _ _ hwindow
  rw [hzero, mul_zero] at he
  exact ⟨hzero, le_antisymm he hE⟩

theorem prefix_contraction :
    (∀ (D : ℝ → ℝ) (r B C k : ℝ), 0 < r → 0 ≤ k → k < 1 →
      (∀ t : ℝ, r ≤ t → D t ≤ B) →
      (∀ h : ℝ, 0 < h → h < r →
        D h ≤ C + k * sSup {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = D t}) →
      ∀ h : ℝ, 0 < h → D h ≤ max B (C/(1-k))) ∧
    (∀ α H E : ℝ, (1:ℝ)/2 < α → 0 ≤ H → 0 ≤ E →
      (∀ ε : ℝ, 0 < ε → H ≤ (1/α-1)*H+ε) →
      (∀ ε : ℝ, 0 < ε → E ≤ (1/α-1)*H+ε) → H = 0 ∧ E = 0) :=
  ⟨dyadic_density_bootstrap, avoidance_error_zero⟩

end MathFleet.W28.PrefixContraction

import ThresholdRegions

namespace W160DegreeTransfer
open scoped BigOperators
noncomputable section

/-- Pointwise union equivalence: the paired certificate adds no points to
the union of the two usable individual certificates. -/
theorem individual_union_iff (d e a b : ℝ) (U W : Prop)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hu : ¬ U → a = 0) (hv : ¬ W → b = 0)
    (hany : U ∨ W) :
    ((U ∧ d ≤ a) ∨ (W ∧ e ≤ b) ∨ d+e ≤ a+b) ↔
      ((U ∧ d ≤ a) ∨ (W ∧ e ≤ b)) := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact select_threshold d e a b U W hd he hu hv hany h
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A finite chain of covered intervals covers its endpoint interval.
No strictness or monotonicity assumption is needed. -/
theorem finite_chain_cover (P : ℝ → Prop) (r : ℕ → ℝ) (n : ℕ)
    (h0 : P (r 0))
    (hstep : ∀ i, i < n → ∀ s, r i ≤ s → s ≤ r (i+1) → P s)
    (s : ℝ) (hs0 : r 0 ≤ s) (hsn : s ≤ r n) : P s := by
  induction n with
  | zero =>
    rw [le_antisymm hsn hs0]
    exact h0
  | succ n ih =>
    by_cases hs : s ≤ r n
    · exact ih (fun i hi => hstep i (Nat.lt_trans hi (Nat.lt_succ_self n))) hs
    · exact hstep n (Nat.lt_succ_self n) s (le_of_lt (lt_of_not_ge hs)) hsn

variable {V : Type*} [Fintype V]

def along (x y : V → ℝ) (s : ℝ) : V → ℝ :=
  fun i => (1-s)*x i + s*y i

/-- A single deficit region covers the full real parameter interval
between two verified endpoints, not just its rational samples. -/
theorem deficit_interval (t x y : V → ℝ) (l r s T : ℝ)
    (hls : l ≤ s) (hsr : s ≤ r)
    (hL : deficit t (along x y l) ≤ T)
    (hR : deficit t (along x y r) ≤ T) :
    deficit t (along x y s) ≤ T := by
  by_cases h : l = r
  · have hs : s = l := by linarith
    rw [hs]
    exact hL
  have hp : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hls.trans hsr) h)
  let a : ℝ := (r-s)/(r-l)
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hsr) hp.le
  have ha1 : a ≤ 1 := by
    dsimp [a]
    apply (div_le_iff₀ hp).2
    linarith
  have hmul : a*(r-l) = r-s := by
    dsimp [a]
    exact div_mul_cancel₀ _ (ne_of_gt hp)
  have hs' : a*l+(1-a)*r = s := by nlinarith only [hmul]
  have heq : (fun i => a*along x y l i+(1-a)*along x y r i) = along x y s := by
    funext i
    unfold along
    calc
      _ = (1-(a*l+(1-a)*r))*x i+(a*l+(1-a)*r)*y i := by ring
      _ = _ := by rw [hs']
  have hcv := deficit_convex t (along x y l) (along x y r) a ha0 ha1
  rw [heq] at hcv
  have h1 := mul_le_mul_of_nonneg_left hL ha0
  have h2 := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr ha1)
  nlinarith only [hcv,h1,h2]

/-- Certificate format: n individual half regions with verified endpoints
at a chain from 0 to 1 suffice for the entire segment. -/
theorem individual_chain_certificate (x y : V → ℝ) (t : ℕ → V → ℝ)
    (T r : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (h0 : r 0 = 0) (h1 : r n = 1)
    (hL : ∀ i, i < n → deficit (t i) (along x y (r i)) ≤ T i)
    (hR : ∀ i, i < n → deficit (t i) (along x y (r (i+1))) ≤ T i)
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ i, i < n ∧ deficit (t i) (along x y s) ≤ T i := by
  refine finite_chain_cover
    (fun z => ∃ i, i < n ∧ deficit (t i) (along x y z) ≤ T i)
    r n ?_ ?_ s ?_ ?_
  · exact ⟨0, hn, hL 0 hn⟩
  · intro i hi z hzL hzR
    exact ⟨i, hi, deficit_interval (t i) x y (r i) (r (i+1)) z (T i)
      hzL hzR (hL i hi) (hR i hi)⟩
  · simpa [h0] using hs0
  · simpa [h1] using hs1

end
end W160DegreeTransfer

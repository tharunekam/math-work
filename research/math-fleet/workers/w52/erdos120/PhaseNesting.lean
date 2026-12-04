module

public import PhaseStrips

public section

namespace Erdos120Research

/-- The phase strip for one frequency has its prescribed physical width. -/
private theorem phaseWidth (z : ℤ) (θ δ c : ℝ) :
    ((z : ℝ) + θ + δ) / c - ((z : ℝ) + θ) / c = δ / c := by
  rw [← sub_div, add_sub_cancel_left]

/-- Given consecutive size separation, every sufficiently long real window
contains an interval of width δ₀/c₀ satisfying all the finite phase demands.
Each index may have its own phase and tolerance. -/
theorem finite_phase_interval (c θ δ : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i ≤ n, 0 < c i)
    (hsep : ∀ i < n, (1 + δ i) / c i ≤ δ (i + 1) / c (i + 1))
    (L R : ℝ) (hwidth : (1 + δ n) / c n ≤ R - L) :
    ∃ l r : ℝ, L ≤ l ∧ r ≤ R ∧ r - l = δ 0 / c 0 ∧
      ∀ x : ℝ, l ≤ x → x ≤ r → ∀ i ≤ n, ∃ z : ℤ,
        (z : ℝ) + θ i ≤ x * c i ∧ x * c i ≤ (z : ℝ) + θ i + δ i := by
  induction n generalizing L R with
  | zero =>
    have hc0 := hc 0 (Nat.le_refl 0)
    obtain ⟨z, hzL, hzR⟩ :=
      contains_phase_strip (δ := δ 0) (θ := θ 0) hc0 hwidth
    refine ⟨_, _, hzL, hzR, phaseWidth z (θ 0) (δ 0) (c 0), ?_⟩
    intro x hxl hxr i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact ⟨z, (div_le_iff₀ hc0).mp hxl, (le_div_iff₀ hc0).mp hxr⟩
  | succ n ih =>
    have hlast := hc (n + 1) (Nat.le_refl _)
    obtain ⟨z, hzL, hzR⟩ :=
      contains_phase_strip (δ := δ (n + 1)) (θ := θ (n + 1)) hlast hwidth
    let lo := ((z : ℝ) + θ (n + 1)) / c (n + 1)
    let hi := ((z : ℝ) + θ (n + 1) + δ (n + 1)) / c (n + 1)
    have hnext : (1 + δ n) / c n ≤ hi - lo :=
      (hsep n (Nat.lt_succ_self _)).trans_eq (phaseWidth z _ _ _).symm
    obtain ⟨l, r, hll, hrr, heq, hphases⟩ :=
      ih (fun i h => hc i (Nat.le_succ_of_le h))
        (fun i h => hsep i (Nat.lt_succ_of_lt h)) lo hi hnext
    refine ⟨l, r, hzL.trans hll, hrr.trans hzR, heq, ?_⟩
    intro x hxl hxr i hidx
    by_cases hprev : i ≤ n
    · exact hphases x hxl hxr i hprev
    · obtain rfl : i = n + 1 := by omega
      exact ⟨z, (div_le_iff₀ hlast).mp (hll.trans hxl),
        (le_div_iff₀ hlast).mp (hxr.trans hrr)⟩

/-- Arbitrarily large positive integers achieve all prescribed phases
with their individual one-sided tolerances. The frequencies and integer
offsets need not be commensurate. -/
theorem positive_integer_interpolates_phases (c θ δ : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i ≤ n, 0 < c i) (hfirst : c 0 ≤ δ 0)
    (hsep : ∀ i < n, (1 + δ i) * c (i + 1) ≤ δ (i + 1) * c i)
    (T : ℝ) :
    ∃ freq : ℤ, 0 < freq ∧ T < (freq : ℝ) ∧ ∀ i ≤ n, ∃ z : ℤ,
      (z : ℝ) + θ i ≤ (freq : ℝ) * c i ∧
      (freq : ℝ) * c i ≤ (z : ℝ) + θ i + δ i := by
  let L := max 0 T + 1
  let R := L + (1 + δ n) / c n
  have hwidth : (1 + δ n) / c n ≤ R - L := by simp [R]
  have hsep' (i : ℕ) (hi : i < n) :
      (1 + δ i) / c i ≤ δ (i + 1) / c (i + 1) :=
    (div_le_div_iff₀ (hc i hi.le) (hc (i+1) hi)).mpr (hsep i hi)
  obtain ⟨l, r, hl, _, hw, hphases⟩ :=
    finite_phase_interval c θ δ n hc hsep' L R hwidth
  have hunit : 1 ≤ δ 0 / c 0 := by
    rw [le_div_iff₀ (hc 0 (Nat.zero_le _)), one_mul]
    exact hfirst
  have hceil := Int.le_ceil l
  have hceilR : (⌈l⌉ : ℝ) ≤ r := by linarith [Int.ceil_lt_add_one l]
  have hL0 : 0 < L := by dsimp [L]; linarith [le_max_left (0:ℝ) T]
  have hLT : T < L := by dsimp [L]; linarith [le_max_right (0:ℝ) T]
  exact ⟨⌈l⌉, Int.ceil_pos.mpr (hL0.trans_le hl),
    (hLT.trans_le hl).trans_le hceil, hphases _ hceil hceilR⟩

end Erdos120Research

#print axioms Erdos120Research.finite_phase_interval
#print axioms Erdos120Research.positive_integer_interpolates_phases

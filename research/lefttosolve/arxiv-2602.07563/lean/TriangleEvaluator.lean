import Mathlib

noncomputable section
namespace WastlundTriangleEvaluator

def height (n k i : ℕ) : ℂ := ((n-k+i : ℕ) : ℂ)
def pivot (m n k i j : ℕ) (z : ℂ) : ℂ :=
  ((m-j:ℕ):ℂ)*height n k i-((i-j:ℕ):ℂ)*z
def side (m i j : ℕ) (z : ℂ) : ℂ := ((i-j+1:ℕ):ℂ)*((m-j:ℕ):ℂ)*z
def corner (m n k i j : ℕ) : ℂ := ((m-j:ℕ):ℂ)*height n k i

/-- Nonzero pivots on the catalog disk. This calculation is from Artnoage's
proposed reduction #172896, file blob 2179c94aa0dc5e15c9e902b785911eceafad4a45. -/
theorem rec_denom_ne_zero {k m n i j : ℕ} {z : ℂ}
    (hk : 0 < k) (hkm : k ≤ m) (hkn : k ≤ n) (hi : i ≤ k) (hji : j < i)
    (hz : ‖z‖ < ((m : ℝ) * n) / k) :
    (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) ≠ 0 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hij_pos : (0 : ℝ) < ((i - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hji)
  have h1 : ((i - j : ℕ) : ℝ) * ‖z‖ < ((i - j : ℕ) : ℝ) * (((m : ℝ) * n) / k) :=
    mul_lt_mul_of_pos_left hz hij_pos
  have h2 : ((i - j : ℕ) : ℝ) * (((m : ℝ) * n) / k) ≤ ((m - j : ℕ) : ℝ) * ((n - k + i : ℕ) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hkR]
    have hjm : j ≤ m := le_trans hji.le (le_trans hi hkm)
    have hcast_ij : ((i - j : ℕ) : ℝ) = (i : ℝ) - j := Nat.cast_sub hji.le
    have hcast_mj : ((m - j : ℕ) : ℝ) = (m : ℝ) - j := Nat.cast_sub hjm
    have hcast_nki : ((n - k + i : ℕ) : ℝ) = (n : ℝ) - k + i := by
      rw [Nat.cast_add, Nat.cast_sub hkn]
    rw [hcast_ij, hcast_mj, hcast_nki]
    have hkmR : (0 : ℝ) ≤ (m : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkm)
    have hknR : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
    have hiR : (0 : ℝ) ≤ (k : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
    have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiff : ((m : ℝ) - j) * ((n : ℝ) - k + i) * k - ((i : ℝ) - j) * ((m : ℝ) * n) =
        (j : ℝ) * n * (m - k) + ((k : ℝ) - i) * m * (n - k) + k * j * (k - i) := by ring
    have hnn : 0 ≤ (j : ℝ) * n * (m - k) + ((k : ℝ) - i) * m * (n - k) + k * j * (k - i) := by
      positivity
    linarith
  intro hzero
  have heq : (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ)) = ((i - j : ℕ) : ℂ) * z :=
    sub_eq_zero.mp hzero
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast] at hnorm
  linarith

/-- One row of scalar divisions. The values past the row's diagonal are
irrelevant; a required output uses only earlier entries in its own triangle. -/
def row (m n k i : ℕ) (z : ℂ) (prev : ℕ → ℂ) : ℕ → ℂ
  | 0 => (height n k i * prev 0) / pivot m n k i 0 z
  | j+1 =>
    if j+1=i then (z*row m n k i z prev j + height n k i * prev j) / height n k i
    else (height n k i * prev (j+1) + (side m i (j+1) z * row m n k i z prev j +
      corner m n k i (j+1) * prev j)) / pivot m n k i (j+1) z

/-- The deterministic triangular evaluation anchored at L₀₀=1. -/
def evaluate (m n k : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0 => fun _ => 1
  | i+1 => row m n k (i+1) z (evaluate m n k z i)

def off (k m n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
    pivot m n k i j z * L i j = height n k i * L (i-1) j +
      if j=0 then 0 else side m i j z * L i (j-1) + corner m n k i j * L (i-1) (j-1)

def diagonal (k n : ℕ) (z : ℂ) (L : ℕ → ℕ → ℂ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k →
    height n k i * L i i = z*L i (i-1)+height n k i * L (i-1) (i-1)

/-- Every array satisfying the original cleared equations agrees with the
explicit evaluation throughout the feasible triangle, not just at its tip. -/
theorem agrees {k m n : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < ((m:ℝ)*n)/k) (L : ℕ → ℕ → ℂ) (h0 : L 0 0=1)
    (ho : off k m n z L) (hd : diagonal k n z L) :
    ∀ i : ℕ, i ≤ k → ∀ j : ℕ, j ≤ i → evaluate m n k z i j = L i j := by
  intro i
  induction i with
  | zero =>
    intro hi j hj
    have hj' : j=0 := by omega
    subst j
    exact h0.symm
  | succ i prev =>
    intro hi j
    have hprev := prev (by omega : i ≤ k)
    have step : ∀ t : ℕ, t ≤ i+1 →
        row m n k (i+1) z (evaluate m n k z i) t = L (i+1) t := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [row,hprev 0 (Nat.zero_le _)]
        have hp : pivot m n k (i+1) 0 z ≠ 0 := rec_denom_ne_zero hk hm hn hi (Nat.zero_lt_succ _) hz
        apply (div_eq_iff hp).mpr
        rw [mul_comm (L (i+1) 0) (pivot m n k (i+1) 0 z)]
        have h := ho (i+1) (by omega) hi 0 (by omega)
        simpa using h.symm
      | succ t curr =>
        intro ht
        have low := curr (by omega : t ≤ i+1)
        by_cases eq : t=i
        · subst t
          rw [row,if_pos rfl,low,hprev i le_rfl]
          have hp : height n k (i+1) ≠ 0 := by
            unfold height
            exact_mod_cast (show n-k+(i+1) ≠ 0 by omega)
          apply (div_eq_iff hp).mpr
          have h := hd (i+1) (by omega) hi
          rw [mul_comm (L _ _) (height n k (i+1))]
          simpa only [Nat.add_sub_cancel] using h.symm
        · have lt : t+1 < i+1 := by omega
          rw [row,if_neg (show t+1 ≠ i+1 by omega),low,hprev (t+1) (by omega),hprev t (by omega)]
          have hp : pivot m n k (i+1) (t+1) z ≠ 0 := rec_denom_ne_zero hk hm hn hi lt hz
          apply (div_eq_iff hp).mpr
          rw [mul_comm (L _ _) (pivot m n k (i+1) (t+1) z)]
          have h := ho (i+1) (by omega) hi (t+1) lt
          simpa using h.symm
    exact step j

end WastlundTriangleEvaluator

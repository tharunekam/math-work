import Mathlib
import CodeEnergy
import LowAnnularWeightBridge0366

/-!
Actual low-annulus proxy mass from the finite lower-mean hypothesis.

Session `sess-20261211-2239-0366` supplies the finite minimum and correction
absorption arguments. Original mathematical attribution remains with
W96/W9061606, 3727, 6b31, polarized-9c42, cca8, c022, and 7759. The only mean
input is the stated finite lower bound on the original endpoint value; the
code, counts, annulus, and proxy weights are unchanged. Empty intervals and
zero mean multipliers are included. No upper mean, desired mass, prescribed
count profile, numerical slack, isolation result, or registered H2/root
conclusion is assumed or asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LowAnnularProxyMass0366

open Finset

/-- A common lower square bound forces a lower bound on the square of the
sum. The minimum is chosen only after the empty set has been handled. -/
private theorem finite_minimum_square (s : Finset ℕ) (f : ℕ → ℕ) (X B : ℕ)
    (lower : ∀ a ∈ s, X ≤ B * (f a) ^ 2) :
    s.card ^ 2 * X ≤ B * (∑ a ∈ s, f a) ^ 2 := by
  classical
  by_cases hempty : s = ∅
  · simp [hempty]
  · have hnonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s f hnonempty
    have hsum : s.card * f a ≤ ∑ b ∈ s, f b := by
      calc
        s.card * f a = ∑ _b ∈ s, f a := by simp
        _ ≤ _ := Finset.sum_le_sum (fun b hb => hmin b hb)
    have hsq := Nat.pow_le_pow_left hsum 2
    calc
      s.card ^ 2 * X ≤ s.card ^ 2 * (B * (f a) ^ 2) :=
        Nat.mul_le_mul_left _ (lower a ha)
      _ = B * (s.card * f a) ^ 2 := by ring
      _ ≤ B * (∑ b ∈ s, f b) ^ 2 := Nat.mul_le_mul_left B hsq

private theorem two_pow_square (K : ℕ) : ((2 : ℕ) ^ K) ^ 2 = (4 : ℕ) ^ K := by
  calc
    ((2 : ℕ) ^ K) ^ 2 = (2 : ℕ) ^ K * (2 : ℕ) ^ K := pow_two _
    _ = ((2 : ℕ) * 2) ^ K := (mul_pow (2 : ℕ) 2 K).symm
    _ = (4 : ℕ) ^ K := rfl

/-- Scale the unchanged CodeEnergy count bound to the common horizon. -/
private theorem scaled_count_lower (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m t j K : ℕ)
    (htj : t < j) (hjK : j ≤ K)
    (lower : (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t)) :
    (4 : ℕ) ^ K ≤
      4168 * m ^ 2 * j *
        ((2 : ℕ) ^ (K - (t + 1)) * Erdos1191.EndpointScale.count b (t + 1)) ^ 2 := by
  have hindex : t + 1 ≤ j := Nat.succ_le_of_lt htj
  have htK : t + 1 ≤ K := hindex.trans hjK
  have hcount : (4 : ℕ) ^ t ≤
      1042 * m ^ 2 * j * (Erdos1191.EndpointScale.count b (t + 1)) ^ 2 :=
    (Erdos1191.CodeEnergy.count_lower b code t m lower).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (1042 * m ^ 2) hindex))
  have hpower : (4 : ℕ) ^ K =
      ((4 : ℕ) * (4 : ℕ) ^ (K - (t + 1))) * (4 : ℕ) ^ t := by
    calc
      (4 : ℕ) ^ K = (4 : ℕ) ^ ((K - (t + 1)) + (t + 1)) :=
        congrArg (fun e : ℕ => (4 : ℕ) ^ e) (Nat.sub_add_cancel htK).symm
      _ = (4 : ℕ) ^ (K - (t + 1)) * (4 : ℕ) ^ (t + 1) := pow_add _ _ _
      _ = _ := by rw [pow_succ]; ring
  calc
    (4 : ℕ) ^ K =
        ((4 : ℕ) * (4 : ℕ) ^ (K - (t + 1))) * (4 : ℕ) ^ t := hpower
    _ ≤ ((4 : ℕ) * (4 : ℕ) ^ (K - (t + 1))) *
        (1042 * m ^ 2 * j * (Erdos1191.EndpointScale.count b (t + 1)) ^ 2) :=
      Nat.mul_le_mul_left _ hcount
    _ = _ := by
      rw [mul_pow, two_pow_square]
      ring

/-- A sufficiently wide interval forces W≥D in the nonempty case, so the
additive correction can be absorbed. Positivity of Q is derived, not assumed. -/
private theorem absorb_square_correction (n Q W D : ℕ) (hD : 0 < D)
    (bound : n ^ 2 * D ^ 2 ≤ Q * (W + D) ^ 2) (wide : 4 * Q ≤ n ^ 2) :
    n ^ 2 * D ^ 2 ≤ 4 * Q * W ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hQpos : 0 < Q := by
      by_contra hnot
      have hz : Q = 0 := by omega
      have hpositive : 0 < n ^ 2 * D ^ 2 :=
        Nat.mul_pos (pow_pos hnpos 2) (pow_pos hD 2)
      rw [hz, zero_mul] at bound
      omega
    have hWD : D ≤ W := by
      by_contra! hbad
      have hsum : W + D < 2 * D := by omega
      have hleftpos : 0 < W + D := by omega
      have hsquare : (W + D) ^ 2 < (2 * D) ^ 2 := by
        rw [pow_two, pow_two]
        exact (Nat.mul_lt_mul_of_pos_left hsum hleftpos).trans_le
          (Nat.mul_le_mul_right (2 * D) hsum.le)
      have hsmall : (W + D) ^ 2 < 4 * D ^ 2 := by
        calc
          (W + D) ^ 2 < (2 * D) ^ 2 := hsquare
          _ = 4 * D ^ 2 := by ring
      have hlarge : Q * (4 * D ^ 2) ≤ Q * (W + D) ^ 2 := by
        calc
          Q * (4 * D ^ 2) = (4 * Q) * D ^ 2 := by ring
          _ ≤ n ^ 2 * D ^ 2 := Nat.mul_le_mul_right _ wide
          _ ≤ Q * (W + D) ^ 2 := bound
      exact (Nat.not_lt_of_ge hlarge) (Nat.mul_lt_mul_of_pos_left hsmall hQpos)
    have hsum : W + D ≤ 2 * W := by omega
    calc
      n ^ 2 * D ^ 2 ≤ Q * (W + D) ^ 2 := bound
      _ ≤ Q * (2 * W) ^ 2 := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left hsum 2)
      _ = 4 * Q * W ^ 2 := by ring

/-- The actual annular proxy mass, with its explicit initial-prefix correction,
is bounded below using only the finite lower mean and the original code. -/
theorem low_annular_proxy_mass_with_correction (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K)
    (lower : ∀ t, i ≤ t → t < j →
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t)) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      16672 * m ^ 2 * j *
        (LowAnnularWeightBridge0366.proxyMass b i j K + (2 : ℕ) ^ K) ^ 2 := by
  have hterm : ∀ t ∈ Finset.Ico i j,
      (4 : ℕ) ^ K ≤ 4168 * m ^ 2 * j *
        ((2 : ℕ) ^ (K - (t + 1)) * Erdos1191.EndpointScale.count b (t + 1)) ^ 2 := by
    intro t ht
    exact scaled_count_lower b code m t j K (Finset.mem_Ico.mp ht).2 hjK
      (lower t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2)
  have hprefix : (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      4168 * m ^ 2 * j * (LowAnnularWeightBridge0366.prefixMass b i j K) ^ 2 := by
    have h := finite_minimum_square (Finset.Ico i j)
      (fun t => (2 : ℕ) ^ (K - (t + 1)) * Erdos1191.EndpointScale.count b (t + 1))
      ((4 : ℕ) ^ K) (4168 * m ^ 2 * j) hterm
    simpa only [Nat.card_Ico, LowAnnularWeightBridge0366.prefixMass] using h
  have hbridge := LowAnnularWeightBridge0366.annular_prefix_le_corrected_proxy
    b code i j K hij hjK
  calc
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
        4168 * m ^ 2 * j * (LowAnnularWeightBridge0366.prefixMass b i j K) ^ 2 := hprefix
    _ ≤ 4168 * m ^ 2 * j *
        (2 * (LowAnnularWeightBridge0366.proxyMass b i j K + (2 : ℕ) ^ K)) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbridge 2)
    _ = _ := by ring

/-- Once the stated finite width dominates the coefficient, absorb the initial
prefix correction without assuming positive m or a separate mass hypothesis. -/
theorem low_annular_proxy_mass (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K)
    (lower : ∀ t, i ≤ t → t < j →
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t))
    (hwide : 66688 * m ^ 2 * j ≤ (j - i) ^ 2) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      66688 * m ^ 2 * j * (LowAnnularWeightBridge0366.proxyMass b i j K) ^ 2 := by
  have hcorrected := low_annular_proxy_mass_with_correction b code m i j K hij hjK lower
  have hbound : (j - i) ^ 2 * ((2 : ℕ) ^ K) ^ 2 ≤
      (16672 * m ^ 2 * j) *
        (LowAnnularWeightBridge0366.proxyMass b i j K + (2 : ℕ) ^ K) ^ 2 := by
    simpa only [two_pow_square] using hcorrected
  have hwide' : 4 * (16672 * m ^ 2 * j) ≤ (j - i) ^ 2 := by
    calc
      4 * (16672 * m ^ 2 * j) = 66688 * m ^ 2 * j := by ring
      _ ≤ (j - i) ^ 2 := hwide
  have habsorbed := absorb_square_correction (j - i) (16672 * m ^ 2 * j)
    (LowAnnularWeightBridge0366.proxyMass b i j K) ((2 : ℕ) ^ K)
    (pow_pos (by decide : (0 : ℕ) < 2) K) hbound hwide'
  calc
    (j - i) ^ 2 * (4 : ℕ) ^ K = (j - i) ^ 2 * ((2 : ℕ) ^ K) ^ 2 := by
      rw [two_pow_square]
    _ ≤ 4 * (16672 * m ^ 2 * j) * (LowAnnularWeightBridge0366.proxyMass b i j K) ^ 2 :=
      habsorbed
    _ = _ := by ring

end LowAnnularProxyMass0366

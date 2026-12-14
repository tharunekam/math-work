import Mathlib
import CodeEnergy
import UniformCounts
import LowAnnularWeightBridge0366

/-!
Fixed-width low-annulus lower mass from the original two-sided means.

Session `sess-20261214-0607-026b` retains the actual excluded-prefix term and
uses the original critical upper count to absorb it. The finite-minimum,
power identity, and scaled-count helper proofs below are copied unchanged
from `LowAnnularProxyMass0366` at Git blob
`d9cf30d9a11a2d69060a88cfb3e4fc58316601f6`, with original credit to session
0366. The annulus and prefix/proxy mass bridge remain those of 0366; the
original mean/count theory and all mathematical attribution remain with
W96/W9061606, 3727, 6b31, polarized-9c42, cca8, c022, 7759, and the inherited
sources. No original source is modified.

The only additional statistical input is the original upper mean at the
lower exponent i. No desired mass, prescribed count profile, positive mean
multiplier, isolation estimate, registered H2, or root conclusion is assumed.
The fixed-width corollary retains every original definition and coefficient.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace E1191Session026b.FixedWidthLowerMass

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

/-- Keep the exact prefix mass before bounding the initial-prefix correction. -/
private theorem prefix_square_lower (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m i j K : ℕ)
    (hjK : j ≤ K)
    (lower : ∀ t, i ≤ t → t < j →
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t)) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      4168 * m ^ 2 * j * (LowAnnularWeightBridge0366.prefixMass b i j K) ^ 2 := by
  have hterm : ∀ t ∈ Finset.Ico i j,
      (4 : ℕ) ^ K ≤ 4168 * m ^ 2 * j *
        ((2 : ℕ) ^ (K - (t + 1)) * Erdos1191.EndpointScale.count b (t + 1)) ^ 2 := by
    intro t ht
    exact scaled_count_lower b code m t j K (Finset.mem_Ico.mp ht).2 hjK
      (lower t (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2)
  have h := finite_minimum_square (Finset.Ico i j)
    (fun t => (2 : ℕ) ^ (K - (t + 1)) * Erdos1191.EndpointScale.count b (t + 1))
    ((4 : ℕ) ^ K) (4168 * m ^ 2 * j) hterm
  simpa only [Nat.card_Ico, LowAnnularWeightBridge0366.prefixMass] using h

/-- A critical upper estimate for the actual correction suffices for
absorption. The empty-band case and positivity of the coefficient are derived
inside the proof, rather than imposed on the original mean multipliers. -/
private theorem absorb_initial_prefix (n X C i W E A : ℕ)
    (hi : 0 < i) (hX : 0 < X)
    (bound : n ^ 2 * X ≤ C * (2 * W + E) ^ 2)
    (upper : i * E ^ 2 ≤ A * X)
    (wide : 4 * C * A ≤ n ^ 2 * i) :
    n ^ 2 * X ≤ 16 * C * W ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hCpos : 0 < C := by
      by_contra hnot
      have hz : C = 0 := by omega
      have hpositive : 0 < n ^ 2 * X := Nat.mul_pos (pow_pos hnpos 2) hX
      rw [hz, zero_mul] at bound
      omega
    have hEW : E ≤ 2 * W := by
      by_contra! hbad
      have hsum : 2 * W + E < 2 * E := by omega
      have hleftpos : 0 < 2 * W + E := by omega
      have hsquare : (2 * W + E) ^ 2 < (2 * E) ^ 2 := by
        rw [pow_two, pow_two]
        exact (Nat.mul_lt_mul_of_pos_left hsum hleftpos).trans_le
          (Nat.mul_le_mul_right (2 * E) hsum.le)
      have hsmall : C * i * (2 * W + E) ^ 2 < C * i * (2 * E) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsquare (Nat.mul_pos hCpos hi)
      have hlarge : C * i * (2 * E) ^ 2 ≤ C * i * (2 * W + E) ^ 2 := by
        calc
          C * i * (2 * E) ^ 2 = 4 * C * (i * E ^ 2) := by ring
          _ ≤ 4 * C * (A * X) := Nat.mul_le_mul_left _ upper
          _ = (4 * C * A) * X := by ring
          _ ≤ (n ^ 2 * i) * X := Nat.mul_le_mul_right _ wide
          _ = i * (n ^ 2 * X) := by ring
          _ ≤ i * (C * (2 * W + E) ^ 2) := Nat.mul_le_mul_left i bound
          _ = C * i * (2 * W + E) ^ 2 := by ring
      exact (Nat.not_lt_of_ge hlarge) hsmall
    have hsum : 2 * W + E ≤ 4 * W := by omega
    calc
      n ^ 2 * X ≤ C * (2 * W + E) ^ 2 := bound
      _ ≤ C * (4 * W) ^ 2 :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsum 2)
      _ = 16 * C * W ^ 2 := by ring

/-- The original upper mean at i controls the exact initial-prefix correction,
so the required low-annulus width can be fixed as i increases. -/
theorem low_annular_proxy_mass_from_upper_mean
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (m M J i j K : ℕ) (hij : i ≤ j) (hjK : j ≤ K)
    (late : 2 * (J + 1) ≤ i)
    (lower : ∀ t ≥ J,
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t))
    (upper : Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ i) ≤ M * (4 : ℕ) ^ i)
    (hwide : 16672 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) * j ≤
      (j - i) ^ 2 * i) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      66688 * m ^ 2 * j * (LowAnnularWeightBridge0366.proxyMass b i j K) ^ 2 := by
  have hprefix := prefix_square_lower b code m i j K hjK
    (fun t hit _htj => lower t (by omega))
  have hbridge := LowAnnularWeightBridge0366.annular_prefix_le_proxy b i j K hij hjK
  have hbound : (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      (4168 * m ^ 2 * j) *
        (2 * LowAnnularWeightBridge0366.proxyMass b i j K +
          (2 : ℕ) ^ (K - i) * Erdos1191.EndpointScale.count b i) ^ 2 :=
    hprefix.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbridge 2))
  have hcritical := Erdos1191.UniformCounts.critical_upper b code m M J i late lower upper
  have hscale : (4 : ℕ) ^ (K - i) * (4 : ℕ) ^ i = (4 : ℕ) ^ K := by
    rw [← pow_add, Nat.sub_add_cancel (hij.trans hjK)]
  have hcorrection : i *
      ((2 : ℕ) ^ (K - i) * Erdos1191.EndpointScale.count b i) ^ 2 ≤
      (1067008 * m ^ 2 * M ^ 2 + 1) * (4 : ℕ) ^ K := by
    calc
      i * ((2 : ℕ) ^ (K - i) * Erdos1191.EndpointScale.count b i) ^ 2 =
          (4 : ℕ) ^ (K - i) * (i * (Erdos1191.EndpointScale.count b i) ^ 2) := by
        rw [mul_pow, two_pow_square]
        ring
      _ ≤ (4 : ℕ) ^ (K - i) *
          ((1067008 * m ^ 2 * M ^ 2 + 1) * (4 : ℕ) ^ i) :=
        Nat.mul_le_mul_left _ hcritical
      _ = (1067008 * m ^ 2 * M ^ 2 + 1) *
          ((4 : ℕ) ^ (K - i) * (4 : ℕ) ^ i) := by ring
      _ = (1067008 * m ^ 2 * M ^ 2 + 1) * (4 : ℕ) ^ K := by rw [hscale]
  have hwide' : 4 * (4168 * m ^ 2 * j) * (1067008 * m ^ 2 * M ^ 2 + 1) ≤
      (j - i) ^ 2 * i := by
    calc
      4 * (4168 * m ^ 2 * j) * (1067008 * m ^ 2 * M ^ 2 + 1) =
          16672 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) * j := by ring
      _ ≤ (j - i) ^ 2 * i := hwide
  have habsorbed := absorb_initial_prefix (j - i) ((4 : ℕ) ^ K)
    (4168 * m ^ 2 * j) i (LowAnnularWeightBridge0366.proxyMass b i j K)
    ((2 : ℕ) ^ (K - i) * Erdos1191.EndpointScale.count b i)
    (1067008 * m ^ 2 * M ^ 2 + 1) (by omega)
    (pow_pos (by decide : (0 : ℕ) < 4) K) hbound hcorrection hwide'
  calc
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
        16 * (4168 * m ^ 2 * j) *
          (LowAnnularWeightBridge0366.proxyMass b i j K) ^ 2 := habsorbed
    _ = 66688 * m ^ 2 * j *
          (LowAnnularWeightBridge0366.proxyMass b i j K) ^ 2 := by ring

/-- A width independent of the initial exponent suffices once i is at least
that width, retaining the upper mean only at the original lower endpoint. -/
theorem low_annular_proxy_mass_fixed_width
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (m M J i w K : ℕ) (hwi : w ≤ i) (hiwK : i + w ≤ K)
    (late : 2 * (J + 1) ≤ i)
    (lower : ∀ t ≥ J,
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t))
    (upper : Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ i) ≤ M * (4 : ℕ) ^ i)
    (hwide : 33344 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) ≤ w ^ 2) :
    w ^ 2 * (4 : ℕ) ^ K ≤
      66688 * m ^ 2 * (i + w) *
        (LowAnnularWeightBridge0366.proxyMass b i (i + w) K) ^ 2 := by
  have hsub : i + w - i = w := by omega
  have hwide' : 16672 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) * (i + w) ≤
      (i + w - i) ^ 2 * i := by
    calc
      16672 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) * (i + w) ≤
          16672 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) * (2 * i) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (33344 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1)) * i := by ring
      _ ≤ w ^ 2 * i := Nat.mul_le_mul_right i hwide
      _ = (i + w - i) ^ 2 * i := by rw [hsub]
  simpa only [hsub] using
    (low_annular_proxy_mass_from_upper_mean b code m M J i (i + w) K
      (by omega) hiwK late lower upper hwide')

end E1191Session026b.FixedWidthLowerMass
